module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge360 (v : Vars) : (S v 0 1 3 = S v 3 4 6) ↔ sem8013 v := by
  change ((v 1 + v 3 + v 9) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge361 (v : Vars) : (S v 0 4 6 < S v 0 0 1) ↔ sem2700 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge362 (v : Vars) : (S v 1 4 6 < S v 0 1 1) ↔ sem2702 v := by
  change ((v 10 + v 12 + v 24) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge363 (v : Vars) : (S v 2 4 6 < S v 0 1 2) ↔ sem2704 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge364 (v : Vars) : (S v 0 1 4 < S v 4 4 6) ↔ sem2705 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 24 + v 24)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge365 (v : Vars) : (S v 0 1 5 < S v 4 5 6) ↔ sem2707 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge366 (v : Vars) : (S v 0 1 6 < S v 4 6 6) ↔ sem2709 v := by
  change ((v 1 + v 6 + v 12) < (v 24 + v 24 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge367 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 6)) ↔ sem2711 v := by
  change ((v 28 + v 29) < (v 32 + v 34)) ↔ ((v 28 + v 29 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge368 (v : Vars) : (S v 0 3 4 = S v 1 3 6) ↔ sem8015 v := by
  change ((v 3 + v 4 + v 19) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 3 + v 4 - v 9 - v 12 + v 19 - v 21) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge369 (v : Vars) : (S v 0 1 6 < S v 0 0 4) ↔ sem2716 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge370 (v : Vars) : (S v 1 1 6 < S v 0 1 4) ↔ sem2718 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge371 (v : Vars) : (S v 1 2 6 < S v 0 2 4) ↔ sem2720 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge372 (v : Vars) : (S v 0 4 4 < S v 1 4 6) ↔ sem2721 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 12 + v 24)) ↔ ((2 * v 4 - v 10 - v 12 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge373 (v : Vars) : (S v 0 4 5 < S v 1 5 6) ↔ sem2723 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge374 (v : Vars) : (S v 0 4 6 < S v 1 6 6) ↔ sem2725 v := by
  change ((v 4 + v 6 + v 24) < (v 12 + v 12 + v 27)) ↔ ((v 4 + v 6 - 2 * v 12 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge375 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 6)) ↔ sem2727 v := by
  change ((v 28 + v 32) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge376 (v : Vars) : (S v 0 3 6 = S v 1 3 4) ↔ sem8017 v := by
  change ((v 3 + v 6 + v 21) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 3 + v 6 - v 9 - v 10 - v 19 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge377 (v : Vars) : (S v 0 1 4 < S v 0 0 6) ↔ sem2348 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 6 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge378 (v : Vars) : (S v 1 1 4 < S v 0 1 6) ↔ sem2350 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 10 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge379 (v : Vars) : (S v 1 2 4 < S v 0 2 6) ↔ sem2346 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge380 (v : Vars) : (S v 0 4 6 < S v 1 4 4) ↔ sem2353 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 6 - 2 * v 10 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge381 (v : Vars) : (S v 0 5 6 < S v 1 4 5) ↔ sem2355 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 11 + v 23)) ↔ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge382 (v : Vars) : (S v 0 6 6 < S v 1 4 6) ↔ sem2357 v := by
  change ((v 6 + v 6 + v 27) < (v 10 + v 12 + v 24)) ↔ ((2 * v 6 - v 10 - v 12 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge383 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 4)) ↔ sem2359 v := by
  change ((v 28 + v 34) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge384 (v : Vars) : (S v 0 0 6 < S v 0 1 4) ↔ sem2347 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 6 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge385 (v : Vars) : (S v 0 1 6 < S v 1 1 4) ↔ sem2349 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 6 - v 7 - 2 * v 10 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge386 (v : Vars) : (S v 0 2 6 < S v 1 2 4) ↔ sem2345 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge387 (v : Vars) : (S v 1 4 4 < S v 0 4 6) ↔ sem2354 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 10 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge388 (v : Vars) : (S v 1 4 5 < S v 0 5 6) ↔ sem2356 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge389 (v : Vars) : (S v 1 4 6 < S v 0 6 6) ↔ sem2358 v := by
  change ((v 10 + v 12 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 10 - v 12 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge390 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 6)) ↔ sem2360 v := by
  change ((v 29 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge391 (v : Vars) : (S v 0 1 4 = S v 3 4 6) ↔ sem8020 v := by
  change ((v 1 + v 4 + v 10) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 4 + v 10 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge392 (v : Vars) : (S v 0 3 6 < S v 0 0 1) ↔ sem2732 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge393 (v : Vars) : (S v 1 3 6 < S v 0 1 1) ↔ sem2734 v := by
  change ((v 9 + v 12 + v 21) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge394 (v : Vars) : (S v 2 3 6 < S v 0 1 2) ↔ sem2736 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge395 (v : Vars) : (S v 3 3 6 < S v 0 1 3) ↔ sem2738 v := by
  change ((v 18 + v 21 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge396 (v : Vars) : (S v 0 1 5 < S v 3 5 6) ↔ sem2739 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge397 (v : Vars) : (S v 0 1 6 < S v 3 6 6) ↔ sem2741 v := by
  change ((v 1 + v 6 + v 12) < (v 21 + v 21 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge398 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 6)) ↔ sem2743 v := by
  change ((v 28 + v 29) < (v 31 + v 34)) ↔ ((v 28 + v 29 - v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge399 (v : Vars) : (S v 0 3 4 = S v 1 4 6) ↔ sem8022 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 4 - v 10 - v 12 + v 19 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 12 + v 19 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge400 (v : Vars) : (S v 0 1 6 < S v 0 0 3) ↔ sem2748 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge401 (v : Vars) : (S v 1 1 6 < S v 0 1 3) ↔ sem2750 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge402 (v : Vars) : (S v 1 2 6 < S v 0 2 3) ↔ sem2752 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 12 + v 14 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge403 (v : Vars) : (S v 1 3 6 < S v 0 3 3) ↔ sem2754 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 12 + v 18 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge404 (v : Vars) : (S v 0 3 5 < S v 1 5 6) ↔ sem2755 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 5 - v 11 - v 12 + v 20 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge405 (v : Vars) : (S v 0 3 6 < S v 1 6 6) ↔ sem2757 v := by
  change ((v 3 + v 6 + v 21) < (v 12 + v 12 + v 27)) ↔ ((v 3 + v 6 - 2 * v 12 + v 21 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge406 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 6)) ↔ sem2759 v := by
  change ((v 28 + v 31) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 31 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge407 (v : Vars) : (S v 0 4 6 = S v 1 3 4) ↔ sem8024 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 6 - v 9 - v 10 - v 19 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 10 - v 19 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge408 (v : Vars) : (S v 0 1 3 < S v 0 0 6) ↔ sem2236 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 6 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge409 (v : Vars) : (S v 1 1 3 < S v 0 1 6) ↔ sem2238 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 9 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge410 (v : Vars) : (S v 1 2 3 < S v 0 2 6) ↔ sem2234 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 9 - v 14 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge411 (v : Vars) : (S v 1 3 3 < S v 0 3 6) ↔ sem2240 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - 2 * v 9 - v 18 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge412 (v : Vars) : (S v 0 5 6 < S v 1 3 5) ↔ sem2243 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 11 + v 20)) ↔ ((v 5 + v 6 - v 9 - v 11 - v 20 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge413 (v : Vars) : (S v 0 6 6 < S v 1 3 6) ↔ sem2245 v := by
  change ((v 6 + v 6 + v 27) < (v 9 + v 12 + v 21)) ↔ ((2 * v 6 - v 9 - v 12 - v 21 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge414 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 3)) ↔ sem2247 v := by
  change ((v 28 + v 34) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge415 (v : Vars) : (S v 0 0 6 < S v 0 1 3) ↔ sem2235 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 6 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge416 (v : Vars) : (S v 0 1 6 < S v 1 1 3) ↔ sem2237 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 6 - v 7 - 2 * v 9 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge417 (v : Vars) : (S v 0 2 6 < S v 1 2 3) ↔ sem2233 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 6 - v 8 - v 9 - v 14 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge418 (v : Vars) : (S v 0 3 6 < S v 1 3 3) ↔ sem2239 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 6 - 2 * v 9 - v 18 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge419 (v : Vars) : (S v 1 3 5 < S v 0 5 6) ↔ sem2244 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 11 - v 20 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge420 (v : Vars) : (S v 1 3 6 < S v 0 6 6) ↔ sem2246 v := by
  change ((v 9 + v 12 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 9 - v 12 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge421 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 6)) ↔ sem2248 v := by
  change ((v 29 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge422 (v : Vars) : (S v 0 1 6 = S v 3 4 6) ↔ sem8027 v := by
  change ((v 1 + v 6 + v 12) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 19 - v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge423 (v : Vars) : (S v 3 4 5 < S v 0 1 5) ↔ sem2570 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge424 (v : Vars) : (S v 0 3 6 = S v 1 4 6) ↔ sem8029 v := by
  change ((v 3 + v 6 + v 21) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 10 - v 12 + v 21 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge425 (v : Vars) : (S v 1 4 5 < S v 0 3 5) ↔ sem2586 v := by
  change ((v 10 + v 11 + v 23) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge426 (v : Vars) : (S v 0 4 6 = S v 1 3 6) ↔ sem8031 v := by
  change ((v 4 + v 6 + v 24) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge427 (v : Vars) : (S v 1 3 5 < S v 0 4 5) ↔ sem2100 v := by
  change ((v 9 + v 11 + v 20) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge428 (v : Vars) : (S v 0 4 5 < S v 1 3 5) ↔ sem2099 v := by
  change ((v 4 + v 5 + v 23) < (v 9 + v 11 + v 20)) ↔ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge429 (v : Vars) : (S v 0 1 4 = S v 0 5 6) ↔ sem8071 v := by
  change ((v 1 + v 4 + v 10) = (v 5 + v 6 + v 26)) ↔ ¬ ((v 1 + v 4 - v 5 - v 6 + v 10 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge430 (v : Vars) : (S v 1 1 4 < S v 1 5 6) ↔ sem2891 v := by
  change ((v 7 + v 10 + v 10) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 10 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge431 (v : Vars) : (S v 1 2 4 < S v 2 5 6) ↔ sem2893 v := by
  change ((v 8 + v 10 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge432 (v : Vars) : (S v 1 3 4 < S v 3 5 6) ↔ sem2895 v := by
  change ((v 9 + v 10 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 9 + v 10 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge433 (v : Vars) : (S v 1 4 4 < S v 4 5 6) ↔ sem2897 v := by
  change ((v 10 + v 10 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 10 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge434 (v : Vars) : (S v 1 4 5 < S v 5 5 6) ↔ sem2899 v := by
  change ((v 10 + v 11 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 10 + v 11 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge435 (v : Vars) : (S v 1 4 6 < S v 5 6 6) ↔ sem2901 v := by
  change ((v 10 + v 12 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 10 + v 12 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge436 (v : Vars) : ((L v 1 + L v 4) < (L v 5 + L v 6)) ↔ sem2903 v := by
  change ((v 29 + v 32) < (v 33 + v 34)) ↔ ((v 29 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge437 (v : Vars) : (S v 0 1 5 = S v 0 4 6) ↔ sem8073 v := by
  change ((v 1 + v 5 + v 11) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 - v 4 + v 5 - v 6 + v 11 - v 24) < 0) ∧ ¬ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge438 (v : Vars) : (S v 1 1 5 < S v 1 4 6) ↔ sem2907 v := by
  change ((v 7 + v 11 + v 11) < (v 10 + v 12 + v 24)) ↔ ((v 7 - v 10 + 2 * v 11 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge439 (v : Vars) : (S v 1 2 5 < S v 2 4 6) ↔ sem2909 v := by
  change ((v 8 + v 11 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge440 (v : Vars) : (S v 1 3 5 < S v 3 4 6) ↔ sem2911 v := by
  change ((v 9 + v 11 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 9 + v 11 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge441 (v : Vars) : (S v 1 4 5 < S v 4 4 6) ↔ sem2913 v := by
  change ((v 10 + v 11 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 10 + v 11 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge442 (v : Vars) : (S v 1 5 5 < S v 4 5 6) ↔ sem2915 v := by
  change ((v 11 + v 11 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 11 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge443 (v : Vars) : (S v 1 5 6 < S v 4 6 6) ↔ sem2917 v := by
  change ((v 11 + v 12 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 11 + v 12 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge444 (v : Vars) : ((L v 1 + L v 5) < (L v 4 + L v 6)) ↔ sem2919 v := by
  change ((v 29 + v 33) < (v 32 + v 34)) ↔ ((v 29 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge445 (v : Vars) : (S v 0 1 6 = S v 0 4 5) ↔ sem8075 v := by
  change ((v 1 + v 6 + v 12) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge446 (v : Vars) : (S v 1 1 6 < S v 1 4 5) ↔ sem2923 v := by
  change ((v 7 + v 12 + v 12) < (v 10 + v 11 + v 23)) ↔ ((v 7 - v 10 - v 11 + 2 * v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge447 (v : Vars) : (S v 1 2 6 < S v 2 4 5) ↔ sem2925 v := by
  change ((v 8 + v 12 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge448 (v : Vars) : (S v 1 3 6 < S v 3 4 5) ↔ sem2927 v := by
  change ((v 9 + v 12 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge449 (v : Vars) : (S v 1 4 6 < S v 4 4 5) ↔ sem2929 v := by
  change ((v 10 + v 12 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 10 + v 12 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge450 (v : Vars) : (S v 1 5 6 < S v 4 5 5) ↔ sem2931 v := by
  change ((v 11 + v 12 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 11 + v 12 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge451 (v : Vars) : (S v 1 6 6 < S v 4 5 6) ↔ sem2933 v := by
  change ((v 12 + v 12 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 12 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge452 (v : Vars) : ((L v 1 + L v 6) < (L v 4 + L v 5)) ↔ sem2935 v := by
  change ((v 29 + v 34) < (v 32 + v 33)) ↔ ((v 29 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge453 (v : Vars) : (S v 1 4 5 < S v 1 1 6) ↔ sem2924 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 10 - v 11 + 2 * v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge454 (v : Vars) : (S v 2 4 5 < S v 1 2 6) ↔ sem2926 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge455 (v : Vars) : (S v 3 4 5 < S v 1 3 6) ↔ sem2928 v := by
  change ((v 19 + v 20 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge456 (v : Vars) : (S v 4 4 5 < S v 1 4 6) ↔ sem2930 v := by
  change ((v 22 + v 23 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge457 (v : Vars) : (S v 4 5 5 < S v 1 5 6) ↔ sem2932 v := by
  change ((v 23 + v 23 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge458 (v : Vars) : (S v 4 5 6 < S v 1 6 6) ↔ sem2934 v := by
  change ((v 23 + v 24 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge459 (v : Vars) : ((L v 4 + L v 5) < (L v 1 + L v 6)) ↔ sem2936 v := by
  change ((v 32 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge460 (v : Vars) : (S v 0 1 4 = S v 1 5 6) ↔ sem8078 v := by
  change ((v 1 + v 4 + v 10) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge461 (v : Vars) : (S v 0 5 6 < S v 0 0 4) ↔ sem2940 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 + 2 * v 4 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge462 (v : Vars) : (S v 0 2 4 < S v 2 5 6) ↔ sem2941 v := by
  change ((v 2 + v 4 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge463 (v : Vars) : (S v 0 3 4 < S v 3 5 6) ↔ sem2943 v := by
  change ((v 3 + v 4 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge464 (v : Vars) : (S v 0 4 4 < S v 4 5 6) ↔ sem2945 v := by
  change ((v 4 + v 4 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 4 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge465 (v : Vars) : (S v 0 4 5 < S v 5 5 6) ↔ sem2947 v := by
  change ((v 4 + v 5 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 4 + v 5 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge466 (v : Vars) : (S v 0 4 6 < S v 5 6 6) ↔ sem2949 v := by
  change ((v 4 + v 6 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 4 + v 6 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge467 (v : Vars) : ((L v 0 + L v 4) < (L v 5 + L v 6)) ↔ sem2951 v := by
  change ((v 28 + v 32) < (v 33 + v 34)) ↔ ((v 28 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge468 (v : Vars) : (S v 0 1 5 = S v 1 4 6) ↔ sem8080 v := by
  change ((v 1 + v 5 + v 11) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 5 - v 10 + v 11 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 10 + v 11 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge469 (v : Vars) : (S v 0 4 6 < S v 0 0 5) ↔ sem2956 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 4 + 2 * v 5 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge470 (v : Vars) : (S v 0 2 5 < S v 2 4 6) ↔ sem2957 v := by
  change ((v 2 + v 5 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 5 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge471 (v : Vars) : (S v 0 3 5 < S v 3 4 6) ↔ sem2959 v := by
  change ((v 3 + v 5 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 3 + v 5 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge472 (v : Vars) : (S v 0 4 5 < S v 4 4 6) ↔ sem2961 v := by
  change ((v 4 + v 5 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 4 + v 5 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge473 (v : Vars) : (S v 0 5 5 < S v 4 5 6) ↔ sem2963 v := by
  change ((v 5 + v 5 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 5 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge474 (v : Vars) : (S v 0 5 6 < S v 4 6 6) ↔ sem2965 v := by
  change ((v 5 + v 6 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 5 + v 6 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge475 (v : Vars) : ((L v 0 + L v 5) < (L v 4 + L v 6)) ↔ sem2967 v := by
  change ((v 28 + v 33) < (v 32 + v 34)) ↔ ((v 28 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge476 (v : Vars) : (S v 0 1 6 = S v 1 4 5) ↔ sem8082 v := by
  change ((v 1 + v 6 + v 12) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 6 - v 10 - v 11 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge477 (v : Vars) : (S v 0 4 5 < S v 0 0 6) ↔ sem2972 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 4 - v 5 + 2 * v 6 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge478 (v : Vars) : (S v 0 2 6 < S v 2 4 5) ↔ sem2973 v := by
  change ((v 2 + v 6 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge479 (v : Vars) : (S v 0 3 6 < S v 3 4 5) ↔ sem2975 v := by
  change ((v 3 + v 6 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
