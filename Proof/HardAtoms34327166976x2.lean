module

public import Proof.HardSem34327166976
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge240 (v : Vars) : (S v 0 5 6 < S v 0 0 2) ↔ sem2412 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge241 (v : Vars) : (S v 0 2 2 < S v 2 5 6) ↔ sem2413 v := by
  change ((v 2 + v 2 + v 13) < (v 16 + v 17 + v 26)) ↔ ((2 * v 2 + v 13 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge242 (v : Vars) : (S v 0 2 3 < S v 3 5 6) ↔ sem2415 v := by
  change ((v 2 + v 3 + v 14) < (v 20 + v 21 + v 26)) ↔ ((v 2 + v 3 + v 14 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge243 (v : Vars) : (S v 0 2 4 < S v 4 5 6) ↔ sem2417 v := by
  change ((v 2 + v 4 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge244 (v : Vars) : (S v 0 2 5 < S v 5 5 6) ↔ sem2419 v := by
  change ((v 2 + v 5 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 2 + v 5 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge245 (v : Vars) : (S v 0 2 6 < S v 5 6 6) ↔ sem2421 v := by
  change ((v 2 + v 6 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 2 + v 6 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge246 (v : Vars) : ((L v 0 + L v 2) < (L v 5 + L v 6)) ↔ sem2423 v := by
  change ((v 28 + v 30) < (v 33 + v 34)) ↔ ((v 28 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge247 (v : Vars) : (S v 0 1 5 = S v 1 2 6) ↔ sem8025 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 1 + v 5 - v 8 + v 11 - v 12 - v 17) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 + v 11 - v 12 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge248 (v : Vars) : (S v 0 2 6 < S v 0 0 5) ↔ sem2428 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 + 2 * v 5 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge249 (v : Vars) : (S v 0 2 5 < S v 2 2 6) ↔ sem2429 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 17 + v 17)) ↔ ((v 2 + v 5 - v 13 + v 16 - 2 * v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge250 (v : Vars) : (S v 0 3 5 < S v 2 3 6) ↔ sem2431 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 17 + v 21)) ↔ ((v 3 + v 5 - v 14 - v 17 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge251 (v : Vars) : (S v 0 4 5 < S v 2 4 6) ↔ sem2433 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 4 + v 5 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge252 (v : Vars) : (S v 0 5 5 < S v 2 5 6) ↔ sem2435 v := by
  change ((v 5 + v 5 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 5 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge253 (v : Vars) : (S v 0 5 6 < S v 2 6 6) ↔ sem2437 v := by
  change ((v 5 + v 6 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 5 + v 6 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge254 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 6)) ↔ sem2439 v := by
  change ((v 28 + v 33) < (v 30 + v 34)) ↔ ((v 28 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge255 (v : Vars) : (S v 0 1 6 = S v 1 2 5) ↔ sem8027 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 1 + v 6 - v 8 - v 11 + v 12 - v 16) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 11 + v 12 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge256 (v : Vars) : (S v 0 2 5 < S v 0 0 6) ↔ sem2444 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 2 - v 5 + 2 * v 6 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge257 (v : Vars) : (S v 0 2 6 < S v 2 2 5) ↔ sem2445 v := by
  change ((v 2 + v 6 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 2 + v 6 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge258 (v : Vars) : (S v 0 3 6 < S v 2 3 5) ↔ sem2447 v := by
  change ((v 3 + v 6 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 3 + v 6 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge259 (v : Vars) : (S v 0 4 6 < S v 2 4 5) ↔ sem2449 v := by
  change ((v 4 + v 6 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 4 + v 6 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge260 (v : Vars) : (S v 0 5 6 < S v 2 5 5) ↔ sem2451 v := by
  change ((v 5 + v 6 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 5 + v 6 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge261 (v : Vars) : (S v 0 6 6 < S v 2 5 6) ↔ sem2453 v := by
  change ((v 6 + v 6 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 6 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge262 (v : Vars) : ((L v 0 + L v 6) < (L v 2 + L v 5)) ↔ sem2455 v := by
  change ((v 28 + v 34) < (v 30 + v 33)) ↔ ((v 28 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge263 (v : Vars) : (S v 0 0 6 < S v 0 2 5) ↔ sem2443 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 5 + v 16)) ↔ ((v 0 - v 2 - v 5 + 2 * v 6 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge264 (v : Vars) : (S v 2 2 5 < S v 0 2 6) ↔ sem2446 v := by
  change ((v 13 + v 16 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge265 (v : Vars) : (S v 2 3 5 < S v 0 3 6) ↔ sem2448 v := by
  change ((v 14 + v 16 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge266 (v : Vars) : (S v 2 4 5 < S v 0 4 6) ↔ sem2450 v := by
  change ((v 15 + v 16 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge267 (v : Vars) : (S v 2 5 5 < S v 0 5 6) ↔ sem2452 v := by
  change ((v 16 + v 16 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge268 (v : Vars) : (S v 2 5 6 < S v 0 6 6) ↔ sem2454 v := by
  change ((v 16 + v 17 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge269 (v : Vars) : ((L v 2 + L v 5) < (L v 0 + L v 6)) ↔ sem2456 v := by
  change ((v 30 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge270 (v : Vars) : (S v 0 1 2 = S v 2 5 6) ↔ sem8030 v := by
  change ((v 1 + v 2 + v 8) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 2 + v 8 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge271 (v : Vars) : (S v 0 5 6 < S v 0 0 1) ↔ sem2460 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge272 (v : Vars) : (S v 1 5 6 < S v 0 1 1) ↔ sem2462 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge273 (v : Vars) : (S v 0 1 3 < S v 3 5 6) ↔ sem2463 v := by
  change ((v 1 + v 3 + v 9) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 3 + v 9 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge274 (v : Vars) : (S v 0 1 4 < S v 4 5 6) ↔ sem2465 v := by
  change ((v 1 + v 4 + v 10) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge275 (v : Vars) : (S v 0 1 5 < S v 5 5 6) ↔ sem2467 v := by
  change ((v 1 + v 5 + v 11) < (v 25 + v 26 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge276 (v : Vars) : (S v 0 1 6 < S v 5 6 6) ↔ sem2469 v := by
  change ((v 1 + v 6 + v 12) < (v 26 + v 26 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge277 (v : Vars) : ((L v 0 + L v 1) < (L v 5 + L v 6)) ↔ sem2471 v := by
  change ((v 28 + v 29) < (v 33 + v 34)) ↔ ((v 28 + v 29 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge278 (v : Vars) : (S v 0 2 5 = S v 1 2 6) ↔ sem8032 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 2 + v 5 - v 8 - v 12 + v 16 - v 17) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge279 (v : Vars) : (S v 0 1 6 < S v 0 0 5) ↔ sem2476 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + 2 * v 5 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge280 (v : Vars) : (S v 1 1 6 < S v 0 1 5) ↔ sem2478 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 + v 11 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge281 (v : Vars) : (S v 0 3 5 < S v 1 3 6) ↔ sem2479 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 12 + v 21)) ↔ ((v 3 + v 5 - v 9 - v 12 + v 20 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge282 (v : Vars) : (S v 0 4 5 < S v 1 4 6) ↔ sem2481 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 12 + v 24)) ↔ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge283 (v : Vars) : (S v 0 5 5 < S v 1 5 6) ↔ sem2483 v := by
  change ((v 5 + v 5 + v 25) < (v 11 + v 12 + v 26)) ↔ ((2 * v 5 - v 11 - v 12 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge284 (v : Vars) : (S v 0 5 6 < S v 1 6 6) ↔ sem2485 v := by
  change ((v 5 + v 6 + v 26) < (v 12 + v 12 + v 27)) ↔ ((v 5 + v 6 - 2 * v 12 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge285 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 6)) ↔ sem2487 v := by
  change ((v 28 + v 33) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge286 (v : Vars) : (S v 0 2 6 = S v 1 2 5) ↔ sem8034 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge287 (v : Vars) : (S v 0 1 5 < S v 0 0 6) ↔ sem2492 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 5 + 2 * v 6 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge288 (v : Vars) : (S v 1 1 5 < S v 0 1 6) ↔ sem2494 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge289 (v : Vars) : (S v 0 3 6 < S v 1 3 5) ↔ sem2495 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge290 (v : Vars) : (S v 0 4 6 < S v 1 4 5) ↔ sem2497 v := by
  change ((v 4 + v 6 + v 24) < (v 10 + v 11 + v 23)) ↔ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge291 (v : Vars) : (S v 0 5 6 < S v 1 5 5) ↔ sem2499 v := by
  change ((v 5 + v 6 + v 26) < (v 11 + v 11 + v 25)) ↔ ((v 5 + v 6 - 2 * v 11 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge292 (v : Vars) : (S v 0 6 6 < S v 1 5 6) ↔ sem2501 v := by
  change ((v 6 + v 6 + v 27) < (v 11 + v 12 + v 26)) ↔ ((2 * v 6 - v 11 - v 12 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge293 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 5)) ↔ sem2503 v := by
  change ((v 28 + v 34) < (v 29 + v 33)) ↔ ((v 28 - v 29 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge294 (v : Vars) : (S v 0 0 6 < S v 0 1 5) ↔ sem2491 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 5 + v 11)) ↔ ((v 0 - v 1 - v 5 + 2 * v 6 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge295 (v : Vars) : (S v 0 1 6 < S v 1 1 5) ↔ sem2493 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 11 + v 11)) ↔ ((v 1 + v 6 - v 7 - 2 * v 11 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge296 (v : Vars) : (S v 1 3 5 < S v 0 3 6) ↔ sem2496 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge297 (v : Vars) : (S v 1 4 5 < S v 0 4 6) ↔ sem2498 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge298 (v : Vars) : (S v 1 5 5 < S v 0 5 6) ↔ sem2500 v := by
  change ((v 11 + v 11 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 11 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge299 (v : Vars) : (S v 1 5 6 < S v 0 6 6) ↔ sem2502 v := by
  change ((v 11 + v 12 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 11 - v 12 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge300 (v : Vars) : ((L v 1 + L v 5) < (L v 0 + L v 6)) ↔ sem2504 v := by
  change ((v 29 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge301 (v : Vars) : (S v 0 1 5 = S v 2 5 6) ↔ sem8037 v := by
  change ((v 1 + v 5 + v 11) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge302 (v : Vars) : (S v 0 2 6 < S v 0 0 1) ↔ sem2508 v := by
  change ((v 2 + v 6 + v 17) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 6 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge303 (v : Vars) : (S v 1 2 6 < S v 0 1 1) ↔ sem2510 v := by
  change ((v 8 + v 12 + v 17) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge304 (v : Vars) : (S v 2 2 6 < S v 0 1 2) ↔ sem2512 v := by
  change ((v 13 + v 17 + v 17) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge305 (v : Vars) : (S v 2 3 6 < S v 0 1 3) ↔ sem2514 v := by
  change ((v 14 + v 17 + v 21) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 17 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge306 (v : Vars) : (S v 2 4 6 < S v 0 1 4) ↔ sem2516 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge307 (v : Vars) : (S v 0 1 6 < S v 2 6 6) ↔ sem2517 v := by
  change ((v 1 + v 6 + v 12) < (v 17 + v 17 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge308 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 6)) ↔ sem2519 v := by
  change ((v 28 + v 29) < (v 30 + v 34)) ↔ ((v 28 + v 29 - v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge309 (v : Vars) : (S v 0 2 5 = S v 1 5 6) ↔ sem8039 v := by
  change ((v 2 + v 5 + v 16) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 2 + v 5 - v 11 - v 12 + v 16 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 11 - v 12 + v 16 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge310 (v : Vars) : (S v 0 1 6 < S v 0 0 2) ↔ sem2524 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge311 (v : Vars) : (S v 1 1 6 < S v 0 1 2) ↔ sem2526 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge312 (v : Vars) : (S v 1 2 6 < S v 0 2 2) ↔ sem2528 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 12 + v 13 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge313 (v : Vars) : (S v 1 3 6 < S v 0 2 3) ↔ sem2530 v := by
  change ((v 9 + v 12 + v 21) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 12 + v 14 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge314 (v : Vars) : (S v 1 4 6 < S v 0 2 4) ↔ sem2532 v := by
  change ((v 10 + v 12 + v 24) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 10 - v 12 + v 15 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge315 (v : Vars) : (S v 0 2 6 < S v 1 6 6) ↔ sem2533 v := by
  change ((v 2 + v 6 + v 17) < (v 12 + v 12 + v 27)) ↔ ((v 2 + v 6 - 2 * v 12 + v 17 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge316 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 6)) ↔ sem2535 v := by
  change ((v 28 + v 30) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 30 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge317 (v : Vars) : (S v 0 5 6 = S v 1 2 5) ↔ sem8041 v := by
  change ((v 5 + v 6 + v 26) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 5 + v 6 - v 8 - v 11 - v 16 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 8 - v 11 - v 16 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge318 (v : Vars) : (S v 0 1 2 < S v 0 0 6) ↔ sem2252 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 6 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge319 (v : Vars) : (S v 1 1 2 < S v 0 1 6) ↔ sem2254 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 8 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge320 (v : Vars) : (S v 1 2 2 < S v 0 2 6) ↔ sem2256 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - 2 * v 8 - v 13 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge321 (v : Vars) : (S v 1 2 3 < S v 0 3 6) ↔ sem2250 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 8 - v 9 - v 14 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge322 (v : Vars) : (S v 0 6 6 < S v 1 2 6) ↔ sem2261 v := by
  change ((v 6 + v 6 + v 27) < (v 8 + v 12 + v 17)) ↔ ((2 * v 6 - v 8 - v 12 - v 17 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge323 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 2)) ↔ sem2263 v := by
  change ((v 28 + v 34) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge324 (v : Vars) : (S v 0 3 6 < S v 1 2 3) ↔ sem2249 v := by
  change ((v 3 + v 6 + v 21) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge325 (v : Vars) : (S v 0 4 6 < S v 1 2 4) ↔ sem2257 v := by
  change ((v 4 + v 6 + v 24) < (v 8 + v 10 + v 15)) ↔ ((v 4 + v 6 - v 8 - v 10 - v 15 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge326 (v : Vars) : (S v 0 1 6 = S v 2 5 6) ↔ sem8044 v := by
  change ((v 1 + v 6 + v 12) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge327 (v : Vars) : (S v 0 2 5 < S v 0 0 1) ↔ sem2540 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge328 (v : Vars) : (S v 1 2 5 < S v 0 1 1) ↔ sem2542 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge329 (v : Vars) : (S v 2 2 5 < S v 0 1 2) ↔ sem2544 v := by
  change ((v 13 + v 16 + v 16) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge330 (v : Vars) : (S v 2 3 5 < S v 0 1 3) ↔ sem2546 v := by
  change ((v 14 + v 16 + v 20) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge331 (v : Vars) : (S v 2 4 5 < S v 0 1 4) ↔ sem2548 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge332 (v : Vars) : (S v 2 5 5 < S v 0 1 5) ↔ sem2550 v := by
  change ((v 16 + v 16 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 16 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge333 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 5)) ↔ sem2551 v := by
  change ((v 28 + v 29) < (v 30 + v 33)) ↔ ((v 28 + v 29 - v 30 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge334 (v : Vars) : (S v 0 2 6 = S v 1 5 6) ↔ sem8046 v := by
  change ((v 2 + v 6 + v 17) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 2 + v 6 - v 11 - v 12 + v 17 - v 26) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 11 - v 12 + v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge335 (v : Vars) : (S v 0 1 5 < S v 0 0 2) ↔ sem2556 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge336 (v : Vars) : (S v 1 1 5 < S v 0 1 2) ↔ sem2558 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge337 (v : Vars) : (S v 1 2 5 < S v 0 2 2) ↔ sem2560 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 11 + v 13 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge338 (v : Vars) : (S v 1 3 5 < S v 0 2 3) ↔ sem2562 v := by
  change ((v 9 + v 11 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 11 + v 14 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge339 (v : Vars) : (S v 1 4 5 < S v 0 2 4) ↔ sem2564 v := by
  change ((v 10 + v 11 + v 23) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 10 - v 11 + v 15 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge340 (v : Vars) : (S v 1 5 5 < S v 0 2 5) ↔ sem2566 v := by
  change ((v 11 + v 11 + v 25) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - 2 * v 11 + v 16 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge341 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 5)) ↔ sem2567 v := by
  change ((v 28 + v 30) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 30 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge342 (v : Vars) : (S v 0 5 6 = S v 1 2 6) ↔ sem8048 v := by
  change ((v 5 + v 6 + v 26) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 5 + v 6 - v 8 - v 12 - v 17 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 8 - v 12 - v 17 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge343 (v : Vars) : (S v 0 1 2 < S v 0 0 5) ↔ sem2188 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 5 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge344 (v : Vars) : (S v 1 1 2 < S v 0 1 5) ↔ sem2190 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 8 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge345 (v : Vars) : (S v 1 2 2 < S v 0 2 5) ↔ sem2192 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - 2 * v 8 - v 13 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge346 (v : Vars) : (S v 1 2 3 < S v 0 3 5) ↔ sem2186 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 8 - v 9 - v 14 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge347 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 2)) ↔ sem2199 v := by
  change ((v 28 + v 33) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge348 (v : Vars) : (S v 0 4 5 < S v 1 2 4) ↔ sem2193 v := by
  change ((v 4 + v 5 + v 23) < (v 8 + v 10 + v 15)) ↔ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge349 (v : Vars) : (S v 0 5 5 < S v 1 2 5) ↔ sem2195 v := by
  change ((v 5 + v 5 + v 25) < (v 8 + v 11 + v 16)) ↔ ((2 * v 5 - v 8 - v 11 - v 16 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge350 (v : Vars) : (S v 0 1 3 = S v 0 4 5) ↔ sem8052 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 + v 3 - v 4 - v 5 + v 9 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 5 + v 9 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge351 (v : Vars) : (S v 1 1 3 < S v 1 4 5) ↔ sem2571 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 11 + v 23)) ↔ ((v 7 + 2 * v 9 - v 10 - v 11 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge352 (v : Vars) : (S v 1 2 3 < S v 2 4 5) ↔ sem2573 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge353 (v : Vars) : (S v 1 3 3 < S v 3 4 5) ↔ sem2575 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 9 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge354 (v : Vars) : (S v 1 3 4 < S v 4 4 5) ↔ sem2577 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge355 (v : Vars) : (S v 1 3 5 < S v 4 5 5) ↔ sem2579 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 9 + v 11 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge356 (v : Vars) : (S v 1 3 6 < S v 4 5 6) ↔ sem2581 v := by
  change ((v 9 + v 12 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 12 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge357 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 5)) ↔ sem2583 v := by
  change ((v 29 + v 31) < (v 32 + v 33)) ↔ ((v 29 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge358 (v : Vars) : (S v 0 1 4 = S v 0 3 5) ↔ sem8054 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 1 - v 3 + v 4 - v 5 + v 10 - v 20) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 5 + v 10 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge359 (v : Vars) : (S v 1 1 4 < S v 1 3 5) ↔ sem2587 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 11 + v 20)) ↔ ((v 7 - v 9 + 2 * v 10 - v 11 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327166976
