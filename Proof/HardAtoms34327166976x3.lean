module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge360 (v : Vars) : (S v 1 2 4 < S v 2 3 5) ↔ sem2589 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge361 (v : Vars) : (S v 1 3 4 < S v 3 3 5) ↔ sem2591 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge362 (v : Vars) : (S v 1 4 4 < S v 3 4 5) ↔ sem2593 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 10 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge363 (v : Vars) : (S v 1 4 5 < S v 3 5 5) ↔ sem2595 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 10 + v 11 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge364 (v : Vars) : (S v 1 4 6 < S v 3 5 6) ↔ sem2597 v := by
  change ((v 10 + v 12 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 12 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge365 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 5)) ↔ sem2599 v := by
  change ((v 29 + v 32) < (v 31 + v 33)) ↔ ((v 29 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge366 (v : Vars) : (S v 0 1 5 = S v 0 3 4) ↔ sem8056 v := by
  change ((v 1 + v 5 + v 11) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 5 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge367 (v : Vars) : (S v 1 1 5 < S v 1 3 4) ↔ sem2603 v := by
  change ((v 7 + v 11 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge368 (v : Vars) : (S v 1 2 5 < S v 2 3 4) ↔ sem2605 v := by
  change ((v 8 + v 11 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 11 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge369 (v : Vars) : (S v 1 3 5 < S v 3 3 4) ↔ sem2607 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 11 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge370 (v : Vars) : (S v 1 4 5 < S v 3 4 4) ↔ sem2609 v := by
  change ((v 10 + v 11 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 11 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge371 (v : Vars) : (S v 1 5 5 < S v 3 4 5) ↔ sem2611 v := by
  change ((v 11 + v 11 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 11 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge372 (v : Vars) : (S v 1 5 6 < S v 3 4 6) ↔ sem2613 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge373 (v : Vars) : ((L v 1 + L v 5) < (L v 3 + L v 4)) ↔ sem2615 v := by
  change ((v 29 + v 33) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge374 (v : Vars) : (S v 1 3 4 < S v 1 1 5) ↔ sem2604 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge375 (v : Vars) : (S v 2 3 4 < S v 1 2 5) ↔ sem2606 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge376 (v : Vars) : (S v 3 3 4 < S v 1 3 5) ↔ sem2608 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge377 (v : Vars) : (S v 3 4 4 < S v 1 4 5) ↔ sem2610 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge378 (v : Vars) : (S v 3 4 5 < S v 1 5 5) ↔ sem2612 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge379 (v : Vars) : (S v 3 4 6 < S v 1 5 6) ↔ sem2614 v := by
  change ((v 19 + v 21 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge380 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 5)) ↔ sem2616 v := by
  change ((v 31 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge381 (v : Vars) : (S v 0 1 3 = S v 1 4 5) ↔ sem8059 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 11 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge382 (v : Vars) : (S v 0 4 5 < S v 0 0 3) ↔ sem2620 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge383 (v : Vars) : (S v 0 2 3 < S v 2 4 5) ↔ sem2621 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge384 (v : Vars) : (S v 0 3 3 < S v 3 4 5) ↔ sem2623 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 3 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge385 (v : Vars) : (S v 0 3 4 < S v 4 4 5) ↔ sem2625 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge386 (v : Vars) : (S v 0 3 5 < S v 4 5 5) ↔ sem2627 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 3 + v 5 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge387 (v : Vars) : (S v 0 3 6 < S v 4 5 6) ↔ sem2629 v := by
  change ((v 3 + v 6 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 6 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge388 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 5)) ↔ sem2631 v := by
  change ((v 28 + v 31) < (v 32 + v 33)) ↔ ((v 28 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge389 (v : Vars) : (S v 0 1 4 = S v 1 3 5) ↔ sem8061 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 11 - v 20) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge390 (v : Vars) : (S v 0 3 5 < S v 0 0 4) ↔ sem2636 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge391 (v : Vars) : (S v 0 2 4 < S v 2 3 5) ↔ sem2637 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge392 (v : Vars) : (S v 0 3 4 < S v 3 3 5) ↔ sem2639 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge393 (v : Vars) : (S v 0 4 4 < S v 3 4 5) ↔ sem2641 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 4 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge394 (v : Vars) : (S v 0 4 5 < S v 3 5 5) ↔ sem2643 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 4 + v 5 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge395 (v : Vars) : (S v 0 4 6 < S v 3 5 6) ↔ sem2645 v := by
  change ((v 4 + v 6 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 6 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge396 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 5)) ↔ sem2647 v := by
  change ((v 28 + v 32) < (v 31 + v 33)) ↔ ((v 28 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge397 (v : Vars) : (S v 0 1 5 = S v 1 3 4) ↔ sem8063 v := by
  change ((v 1 + v 5 + v 11) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge398 (v : Vars) : (S v 0 3 4 < S v 0 0 5) ↔ sem2652 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 5 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge399 (v : Vars) : (S v 0 2 5 < S v 2 3 4) ↔ sem2653 v := by
  change ((v 2 + v 5 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge400 (v : Vars) : (S v 0 3 5 < S v 3 3 4) ↔ sem2655 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 5 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge401 (v : Vars) : (S v 0 4 5 < S v 3 4 4) ↔ sem2657 v := by
  change ((v 4 + v 5 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 5 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge402 (v : Vars) : (S v 0 5 5 < S v 3 4 5) ↔ sem2659 v := by
  change ((v 5 + v 5 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 5 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge403 (v : Vars) : (S v 0 5 6 < S v 3 4 6) ↔ sem2661 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 5 + v 6 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge404 (v : Vars) : ((L v 0 + L v 5) < (L v 3 + L v 4)) ↔ sem2663 v := by
  change ((v 28 + v 33) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge405 (v : Vars) : (S v 0 0 5 < S v 0 3 4) ↔ sem2651 v := by
  change ((v 0 + v 5 + v 5) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 5 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge406 (v : Vars) : (S v 2 3 4 < S v 0 2 5) ↔ sem2654 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge407 (v : Vars) : (S v 3 3 4 < S v 0 3 5) ↔ sem2656 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge408 (v : Vars) : (S v 3 4 4 < S v 0 4 5) ↔ sem2658 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge409 (v : Vars) : (S v 3 4 5 < S v 0 5 5) ↔ sem2660 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge410 (v : Vars) : (S v 3 4 6 < S v 0 5 6) ↔ sem2662 v := by
  change ((v 19 + v 21 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge411 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 5)) ↔ sem2664 v := by
  change ((v 31 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge412 (v : Vars) : (S v 0 1 3 = S v 3 4 5) ↔ sem8066 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge413 (v : Vars) : (S v 0 4 5 < S v 0 0 1) ↔ sem2668 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge414 (v : Vars) : (S v 1 4 5 < S v 0 1 1) ↔ sem2670 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge415 (v : Vars) : (S v 2 4 5 < S v 0 1 2) ↔ sem2672 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge416 (v : Vars) : (S v 0 1 4 < S v 4 4 5) ↔ sem2673 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 23 + v 23)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge417 (v : Vars) : (S v 0 1 5 < S v 4 5 5) ↔ sem2675 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 23 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge418 (v : Vars) : (S v 0 1 6 < S v 4 5 6) ↔ sem2677 v := by
  change ((v 1 + v 6 + v 12) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge419 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 5)) ↔ sem2679 v := by
  change ((v 28 + v 29) < (v 32 + v 33)) ↔ ((v 28 + v 29 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge420 (v : Vars) : (S v 0 3 4 = S v 1 3 5) ↔ sem8068 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 3 + v 4 - v 9 - v 11 + v 19 - v 20) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge421 (v : Vars) : (S v 0 1 5 < S v 0 0 4) ↔ sem2684 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge422 (v : Vars) : (S v 1 1 5 < S v 0 1 4) ↔ sem2686 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge423 (v : Vars) : (S v 1 2 5 < S v 0 2 4) ↔ sem2688 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 11 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge424 (v : Vars) : (S v 0 4 4 < S v 1 4 5) ↔ sem2689 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 11 + v 23)) ↔ ((2 * v 4 - v 10 - v 11 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge425 (v : Vars) : (S v 0 4 5 < S v 1 5 5) ↔ sem2691 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 11 + v 25)) ↔ ((v 4 + v 5 - 2 * v 11 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge426 (v : Vars) : (S v 0 4 6 < S v 1 5 6) ↔ sem2693 v := by
  change ((v 4 + v 6 + v 24) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge427 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 5)) ↔ sem2695 v := by
  change ((v 28 + v 32) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge428 (v : Vars) : (S v 0 3 5 = S v 1 3 4) ↔ sem8070 v := by
  change ((v 3 + v 5 + v 20) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge429 (v : Vars) : (S v 0 1 4 < S v 0 0 5) ↔ sem2300 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 5 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge430 (v : Vars) : (S v 1 1 4 < S v 0 1 5) ↔ sem2302 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge431 (v : Vars) : (S v 1 2 4 < S v 0 2 5) ↔ sem2298 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge432 (v : Vars) : (S v 0 4 5 < S v 1 4 4) ↔ sem2305 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 5 - 2 * v 10 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge433 (v : Vars) : (S v 0 5 5 < S v 1 4 5) ↔ sem2307 v := by
  change ((v 5 + v 5 + v 25) < (v 10 + v 11 + v 23)) ↔ ((2 * v 5 - v 10 - v 11 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge434 (v : Vars) : (S v 0 5 6 < S v 1 4 6) ↔ sem2309 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 12 + v 24)) ↔ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge435 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 4)) ↔ sem2311 v := by
  change ((v 28 + v 33) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge436 (v : Vars) : (S v 0 2 5 < S v 1 2 4) ↔ sem2297 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge437 (v : Vars) : (S v 0 1 4 = S v 3 4 5) ↔ sem8073 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge438 (v : Vars) : (S v 0 3 5 < S v 0 0 1) ↔ sem2700 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge439 (v : Vars) : (S v 1 3 5 < S v 0 1 1) ↔ sem2702 v := by
  change ((v 9 + v 11 + v 20) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge440 (v : Vars) : (S v 2 3 5 < S v 0 1 2) ↔ sem2704 v := by
  change ((v 14 + v 16 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge441 (v : Vars) : (S v 3 3 5 < S v 0 1 3) ↔ sem2706 v := by
  change ((v 18 + v 20 + v 20) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge442 (v : Vars) : (S v 0 1 5 < S v 3 5 5) ↔ sem2707 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 20 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge443 (v : Vars) : (S v 0 1 6 < S v 3 5 6) ↔ sem2709 v := by
  change ((v 1 + v 6 + v 12) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge444 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 5)) ↔ sem2711 v := by
  change ((v 28 + v 29) < (v 31 + v 33)) ↔ ((v 28 + v 29 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge445 (v : Vars) : (S v 0 3 4 = S v 1 4 5) ↔ sem8075 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 4 - v 10 - v 11 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 11 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge446 (v : Vars) : (S v 0 1 5 < S v 0 0 3) ↔ sem2716 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge447 (v : Vars) : (S v 1 1 5 < S v 0 1 3) ↔ sem2718 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge448 (v : Vars) : (S v 1 2 5 < S v 0 2 3) ↔ sem2720 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 11 + v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge449 (v : Vars) : (S v 1 3 5 < S v 0 3 3) ↔ sem2722 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 11 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge450 (v : Vars) : (S v 0 3 5 < S v 1 5 5) ↔ sem2723 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 11 + v 25)) ↔ ((v 3 + v 5 - 2 * v 11 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge451 (v : Vars) : (S v 0 3 6 < S v 1 5 6) ↔ sem2725 v := by
  change ((v 3 + v 6 + v 21) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 6 - v 11 - v 12 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge452 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 5)) ↔ sem2727 v := by
  change ((v 28 + v 31) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge453 (v : Vars) : (S v 0 4 5 = S v 1 3 4) ↔ sem8077 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 5 - v 9 - v 10 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 10 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge454 (v : Vars) : (S v 0 1 3 < S v 0 0 5) ↔ sem2172 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 5 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge455 (v : Vars) : (S v 1 1 3 < S v 0 1 5) ↔ sem2174 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 9 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge456 (v : Vars) : (S v 1 2 3 < S v 0 2 5) ↔ sem2170 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 9 - v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge457 (v : Vars) : (S v 0 5 5 < S v 1 3 5) ↔ sem2179 v := by
  change ((v 5 + v 5 + v 25) < (v 9 + v 11 + v 20)) ↔ ((2 * v 5 - v 9 - v 11 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge458 (v : Vars) : (S v 0 5 6 < S v 1 3 6) ↔ sem2181 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 12 + v 21)) ↔ ((v 5 + v 6 - v 9 - v 12 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge459 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 3)) ↔ sem2183 v := by
  change ((v 28 + v 33) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge460 (v : Vars) : (S v 0 2 5 < S v 1 2 3) ↔ sem2169 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 5 - v 8 - v 9 - v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge461 (v : Vars) : (S v 0 3 5 < S v 1 3 3) ↔ sem2175 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 5 - 2 * v 9 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge462 (v : Vars) : (S v 0 1 5 = S v 3 4 5) ↔ sem8080 v := by
  change ((v 1 + v 5 + v 11) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 5 + v 11 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge463 (v : Vars) : (S v 0 3 4 < S v 0 0 1) ↔ sem2732 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge464 (v : Vars) : (S v 1 3 4 < S v 0 1 1) ↔ sem2734 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge465 (v : Vars) : (S v 2 3 4 < S v 0 1 2) ↔ sem2736 v := by
  change ((v 14 + v 15 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge466 (v : Vars) : (S v 3 3 4 < S v 0 1 3) ↔ sem2738 v := by
  change ((v 18 + v 19 + v 19) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge467 (v : Vars) : (S v 3 4 4 < S v 0 1 4) ↔ sem2740 v := by
  change ((v 19 + v 19 + v 22) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge468 (v : Vars) : (S v 0 1 6 < S v 3 4 6) ↔ sem2741 v := by
  change ((v 1 + v 6 + v 12) < (v 19 + v 21 + v 24)) ↔ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge469 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 4)) ↔ sem2743 v := by
  change ((v 28 + v 29) < (v 31 + v 32)) ↔ ((v 28 + v 29 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge470 (v : Vars) : (S v 0 3 5 = S v 1 4 5) ↔ sem8082 v := by
  change ((v 3 + v 5 + v 20) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 5 - v 10 - v 11 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge471 (v : Vars) : (S v 0 1 4 < S v 0 0 3) ↔ sem2748 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge472 (v : Vars) : (S v 1 1 4 < S v 0 1 3) ↔ sem2750 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge473 (v : Vars) : (S v 1 2 4 < S v 0 2 3) ↔ sem2752 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 10 + v 14 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge474 (v : Vars) : (S v 1 3 4 < S v 0 3 3) ↔ sem2754 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 10 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge475 (v : Vars) : (S v 1 4 4 < S v 0 3 4) ↔ sem2756 v := by
  change ((v 10 + v 10 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 10 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge476 (v : Vars) : (S v 0 3 6 < S v 1 4 6) ↔ sem2757 v := by
  change ((v 3 + v 6 + v 21) < (v 10 + v 12 + v 24)) ↔ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge477 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 4)) ↔ sem2759 v := by
  change ((v 28 + v 31) < (v 29 + v 32)) ↔ ((v 28 - v 29 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge478 (v : Vars) : (S v 0 4 5 = S v 1 3 5) ↔ sem8084 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge479 (v : Vars) : (S v 0 1 3 < S v 0 0 4) ↔ sem2092 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 4 - v 9))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
