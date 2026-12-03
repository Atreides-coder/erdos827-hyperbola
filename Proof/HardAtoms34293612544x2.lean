module

public import Proof.HardSem34293612544
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge240 (v : Vars) : (S v 3 3 5 < S v 0 1 3) ↔ sem2546 v := by
  change ((v 18 + v 20 + v 20) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge241 (v : Vars) : (S v 0 1 5 < S v 3 5 5) ↔ sem2547 v := by
  change ((v 1 + v 5 + v 11) < (v 20 + v 20 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge242 (v : Vars) : (S v 0 1 6 < S v 3 5 6) ↔ sem2549 v := by
  change ((v 1 + v 6 + v 12) < (v 20 + v 21 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge243 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 5)) ↔ sem2551 v := by
  change ((v 28 + v 29) < (v 31 + v 33)) ↔ ((v 28 + v 29 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge244 (v : Vars) : (S v 0 3 4 = S v 1 4 5) ↔ sem7986 v := by
  change ((v 3 + v 4 + v 19) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 4 - v 10 - v 11 + v 19 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 4 - v 10 - v 11 + v 19 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge245 (v : Vars) : (S v 0 1 5 < S v 0 0 3) ↔ sem2556 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge246 (v : Vars) : (S v 1 1 5 < S v 0 1 3) ↔ sem2558 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge247 (v : Vars) : (S v 1 2 5 < S v 0 2 3) ↔ sem2560 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 11 + v 14 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge248 (v : Vars) : (S v 1 3 5 < S v 0 3 3) ↔ sem2562 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 11 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge249 (v : Vars) : (S v 0 3 5 < S v 1 5 5) ↔ sem2563 v := by
  change ((v 3 + v 5 + v 20) < (v 11 + v 11 + v 25)) ↔ ((v 3 + v 5 - 2 * v 11 + v 20 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge250 (v : Vars) : (S v 0 3 6 < S v 1 5 6) ↔ sem2565 v := by
  change ((v 3 + v 6 + v 21) < (v 11 + v 12 + v 26)) ↔ ((v 3 + v 6 - v 11 - v 12 + v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge251 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 5)) ↔ sem2567 v := by
  change ((v 28 + v 31) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge252 (v : Vars) : (S v 0 4 5 = S v 1 3 4) ↔ sem7988 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 4 + v 5 - v 9 - v 10 - v 19 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 10 - v 19 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge253 (v : Vars) : (S v 0 1 3 < S v 0 0 5) ↔ sem2172 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 5 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge254 (v : Vars) : (S v 1 1 3 < S v 0 1 5) ↔ sem2174 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 9 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge255 (v : Vars) : (S v 1 2 3 < S v 0 2 5) ↔ sem2170 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 9 - v 14 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge256 (v : Vars) : (S v 1 3 3 < S v 0 3 5) ↔ sem2176 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - 2 * v 9 - v 18 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge257 (v : Vars) : (S v 0 5 5 < S v 1 3 5) ↔ sem2179 v := by
  change ((v 5 + v 5 + v 25) < (v 9 + v 11 + v 20)) ↔ ((2 * v 5 - v 9 - v 11 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge258 (v : Vars) : (S v 0 5 6 < S v 1 3 6) ↔ sem2181 v := by
  change ((v 5 + v 6 + v 26) < (v 9 + v 12 + v 21)) ↔ ((v 5 + v 6 - v 9 - v 12 - v 21 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge259 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 3)) ↔ sem2183 v := by
  change ((v 28 + v 33) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge260 (v : Vars) : (S v 0 0 5 < S v 0 1 3) ↔ sem2171 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 5 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge261 (v : Vars) : (S v 0 1 5 < S v 1 1 3) ↔ sem2173 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 5 - v 7 - 2 * v 9 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge262 (v : Vars) : (S v 0 2 5 < S v 1 2 3) ↔ sem2169 v := by
  change ((v 2 + v 5 + v 16) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 5 - v 8 - v 9 - v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge263 (v : Vars) : (S v 0 3 5 < S v 1 3 3) ↔ sem2175 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 5 - 2 * v 9 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge264 (v : Vars) : (S v 1 3 5 < S v 0 5 5) ↔ sem2180 v := by
  change ((v 9 + v 11 + v 20) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 9 - v 11 - v 20 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge265 (v : Vars) : (S v 1 3 6 < S v 0 5 6) ↔ sem2182 v := by
  change ((v 9 + v 12 + v 21) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 9 - v 12 - v 21 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge266 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 5)) ↔ sem2184 v := by
  change ((v 29 + v 31) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 31 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge267 (v : Vars) : (S v 0 1 5 = S v 3 4 5) ↔ sem7991 v := by
  change ((v 1 + v 5 + v 11) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 1 + v 5 + v 11 - v 19 - v 20 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 19 - v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge268 (v : Vars) : (S v 0 3 4 < S v 0 0 1) ↔ sem2572 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 3 - v 4 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge269 (v : Vars) : (S v 1 3 4 < S v 0 1 1) ↔ sem2574 v := by
  change ((v 9 + v 10 + v 19) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 9 - v 10 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge270 (v : Vars) : (S v 2 3 4 < S v 0 1 2) ↔ sem2576 v := by
  change ((v 14 + v 15 + v 19) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge271 (v : Vars) : (S v 3 3 4 < S v 0 1 3) ↔ sem2578 v := by
  change ((v 18 + v 19 + v 19) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 18 - 2 * v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge272 (v : Vars) : (S v 3 4 4 < S v 0 1 4) ↔ sem2580 v := by
  change ((v 19 + v 19 + v 22) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - 2 * v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge273 (v : Vars) : (S v 0 1 6 < S v 3 4 6) ↔ sem2581 v := by
  change ((v 1 + v 6 + v 12) < (v 19 + v 21 + v 24)) ↔ ((v 1 + v 6 + v 12 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge274 (v : Vars) : ((L v 0 + L v 1) < (L v 3 + L v 4)) ↔ sem2583 v := by
  change ((v 28 + v 29) < (v 31 + v 32)) ↔ ((v 28 + v 29 - v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge275 (v : Vars) : (S v 0 3 5 = S v 1 4 5) ↔ sem7993 v := by
  change ((v 3 + v 5 + v 20) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 3 + v 5 - v 10 - v 11 + v 20 - v 23) < 0) ∧ ¬ (0 < (v 3 + v 5 - v 10 - v 11 + v 20 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge276 (v : Vars) : (S v 0 1 4 < S v 0 0 3) ↔ sem2588 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 - v 1 + 2 * v 3 - v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge277 (v : Vars) : (S v 1 1 4 < S v 0 1 3) ↔ sem2590 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 7 + v 9 - 2 * v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge278 (v : Vars) : (S v 1 2 4 < S v 0 2 3) ↔ sem2592 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 8 - v 10 + v 14 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge279 (v : Vars) : (S v 1 3 4 < S v 0 3 3) ↔ sem2594 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 3 + v 18)) ↔ (0 < (2 * v 3 - v 9 - v 10 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge280 (v : Vars) : (S v 1 4 4 < S v 0 3 4) ↔ sem2596 v := by
  change ((v 10 + v 10 + v 22) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 10 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge281 (v : Vars) : (S v 0 3 6 < S v 1 4 6) ↔ sem2597 v := by
  change ((v 3 + v 6 + v 21) < (v 10 + v 12 + v 24)) ↔ ((v 3 + v 6 - v 10 - v 12 + v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge282 (v : Vars) : ((L v 0 + L v 3) < (L v 1 + L v 4)) ↔ sem2599 v := by
  change ((v 28 + v 31) < (v 29 + v 32)) ↔ ((v 28 - v 29 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge283 (v : Vars) : (S v 0 4 5 = S v 1 3 5) ↔ sem7995 v := by
  change ((v 4 + v 5 + v 23) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 4 + v 5 - v 9 - v 11 - v 20 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 9 - v 11 - v 20 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge284 (v : Vars) : (S v 0 1 3 < S v 0 0 4) ↔ sem2092 v := by
  change ((v 1 + v 3 + v 9) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 - v 3 + 2 * v 4 - v 9))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge285 (v : Vars) : (S v 1 1 3 < S v 0 1 4) ↔ sem2094 v := by
  change ((v 7 + v 9 + v 9) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 - 2 * v 9 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge286 (v : Vars) : (S v 1 2 3 < S v 0 2 4) ↔ sem2090 v := by
  change ((v 8 + v 9 + v 14) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 9 - v 14 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge287 (v : Vars) : (S v 1 3 3 < S v 0 3 4) ↔ sem2096 v := by
  change ((v 9 + v 9 + v 18) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - 2 * v 9 - v 18 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge288 (v : Vars) : (S v 1 3 4 < S v 0 4 4) ↔ sem2098 v := by
  change ((v 9 + v 10 + v 19) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 9 - v 10 - v 19 + v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge289 (v : Vars) : (S v 0 4 6 < S v 1 3 6) ↔ sem2101 v := by
  change ((v 4 + v 6 + v 24) < (v 9 + v 12 + v 21)) ↔ ((v 4 + v 6 - v 9 - v 12 - v 21 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge290 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 3)) ↔ sem2103 v := by
  change ((v 28 + v 32) < (v 29 + v 31)) ↔ ((v 28 - v 29 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge291 (v : Vars) : (S v 0 0 4 < S v 0 1 3) ↔ sem2091 v := by
  change ((v 0 + v 4 + v 4) < (v 1 + v 3 + v 9)) ↔ ((v 0 - v 1 - v 3 + 2 * v 4 - v 9) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge292 (v : Vars) : (S v 0 1 4 < S v 1 1 3) ↔ sem2093 v := by
  change ((v 1 + v 4 + v 10) < (v 7 + v 9 + v 9)) ↔ ((v 1 + v 4 - v 7 - 2 * v 9 + v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge293 (v : Vars) : (S v 0 2 4 < S v 1 2 3) ↔ sem2089 v := by
  change ((v 2 + v 4 + v 15) < (v 8 + v 9 + v 14)) ↔ ((v 2 + v 4 - v 8 - v 9 - v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge294 (v : Vars) : (S v 0 3 4 < S v 1 3 3) ↔ sem2095 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 9 + v 18)) ↔ ((v 3 + v 4 - 2 * v 9 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge295 (v : Vars) : (S v 0 4 4 < S v 1 3 4) ↔ sem2097 v := by
  change ((v 4 + v 4 + v 22) < (v 9 + v 10 + v 19)) ↔ ((2 * v 4 - v 9 - v 10 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge296 (v : Vars) : (S v 1 3 6 < S v 0 4 6) ↔ sem2102 v := by
  change ((v 9 + v 12 + v 21) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 9 - v 12 - v 21 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge297 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 4)) ↔ sem2104 v := by
  change ((v 29 + v 31) < (v 28 + v 32)) ↔ (0 < (v 28 - v 29 - v 31 + v 32))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge298 (v : Vars) : (S v 0 1 3 = S v 0 4 6) ↔ sem7999 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 + v 3 - v 4 - v 6 + v 9 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 6 + v 9 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge299 (v : Vars) : (S v 1 1 3 < S v 1 4 6) ↔ sem2603 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 12 + v 24)) ↔ ((v 7 + 2 * v 9 - v 10 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge300 (v : Vars) : (S v 1 2 3 < S v 2 4 6) ↔ sem2605 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge301 (v : Vars) : (S v 1 3 3 < S v 3 4 6) ↔ sem2607 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 9 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge302 (v : Vars) : (S v 1 3 4 < S v 4 4 6) ↔ sem2609 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge303 (v : Vars) : (S v 1 3 5 < S v 4 5 6) ↔ sem2611 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 11 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge304 (v : Vars) : (S v 1 3 6 < S v 4 6 6) ↔ sem2613 v := by
  change ((v 9 + v 12 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 9 + v 12 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge305 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 6)) ↔ sem2615 v := by
  change ((v 29 + v 31) < (v 32 + v 34)) ↔ ((v 29 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge306 (v : Vars) : (S v 0 1 4 = S v 0 3 6) ↔ sem8001 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 6 + v 21)) ↔ ¬ ((v 1 - v 3 + v 4 - v 6 + v 10 - v 21) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 6 + v 10 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge307 (v : Vars) : (S v 1 1 4 < S v 1 3 6) ↔ sem2619 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 12 + v 21)) ↔ ((v 7 - v 9 + 2 * v 10 - v 12 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge308 (v : Vars) : (S v 1 2 4 < S v 2 3 6) ↔ sem2621 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge309 (v : Vars) : (S v 1 3 4 < S v 3 3 6) ↔ sem2623 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge310 (v : Vars) : (S v 1 4 4 < S v 3 4 6) ↔ sem2625 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 10 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge311 (v : Vars) : (S v 1 4 5 < S v 3 5 6) ↔ sem2627 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 11 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge312 (v : Vars) : (S v 1 4 6 < S v 3 6 6) ↔ sem2629 v := by
  change ((v 10 + v 12 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 10 + v 12 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge313 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 6)) ↔ sem2631 v := by
  change ((v 29 + v 32) < (v 31 + v 34)) ↔ ((v 29 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge314 (v : Vars) : (S v 0 1 6 = S v 0 3 4) ↔ sem8003 v := by
  change ((v 1 + v 6 + v 12) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 6 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 6 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge315 (v : Vars) : (S v 1 1 6 < S v 1 3 4) ↔ sem2635 v := by
  change ((v 7 + v 12 + v 12) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 12 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge316 (v : Vars) : (S v 1 2 6 < S v 2 3 4) ↔ sem2637 v := by
  change ((v 8 + v 12 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 12 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge317 (v : Vars) : (S v 1 3 6 < S v 3 3 4) ↔ sem2639 v := by
  change ((v 9 + v 12 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 12 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge318 (v : Vars) : (S v 1 4 6 < S v 3 4 4) ↔ sem2641 v := by
  change ((v 10 + v 12 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 12 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge319 (v : Vars) : (S v 1 5 6 < S v 3 4 5) ↔ sem2643 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge320 (v : Vars) : (S v 1 6 6 < S v 3 4 6) ↔ sem2645 v := by
  change ((v 12 + v 12 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 12 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge321 (v : Vars) : ((L v 1 + L v 6) < (L v 3 + L v 4)) ↔ sem2647 v := by
  change ((v 29 + v 34) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge322 (v : Vars) : (S v 1 3 4 < S v 1 1 6) ↔ sem2636 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 12 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge323 (v : Vars) : (S v 2 3 4 < S v 1 2 6) ↔ sem2638 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge324 (v : Vars) : (S v 3 3 4 < S v 1 3 6) ↔ sem2640 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge325 (v : Vars) : (S v 3 4 4 < S v 1 4 6) ↔ sem2642 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge326 (v : Vars) : (S v 3 4 5 < S v 1 5 6) ↔ sem2644 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge327 (v : Vars) : (S v 3 4 6 < S v 1 6 6) ↔ sem2646 v := by
  change ((v 19 + v 21 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge328 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 6)) ↔ sem2648 v := by
  change ((v 31 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge329 (v : Vars) : (S v 0 1 3 = S v 1 4 6) ↔ sem8006 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge330 (v : Vars) : (S v 0 4 6 < S v 0 0 3) ↔ sem2652 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge331 (v : Vars) : (S v 0 2 3 < S v 2 4 6) ↔ sem2653 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge332 (v : Vars) : (S v 0 3 3 < S v 3 4 6) ↔ sem2655 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 21 + v 24)) ↔ ((2 * v 3 + v 18 - v 19 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge333 (v : Vars) : (S v 0 3 4 < S v 4 4 6) ↔ sem2657 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 24 + v 24)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge334 (v : Vars) : (S v 0 3 5 < S v 4 5 6) ↔ sem2659 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 5 + v 20 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge335 (v : Vars) : (S v 0 3 6 < S v 4 6 6) ↔ sem2661 v := by
  change ((v 3 + v 6 + v 21) < (v 24 + v 24 + v 27)) ↔ ((v 3 + v 6 + v 21 - 2 * v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge336 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 6)) ↔ sem2663 v := by
  change ((v 28 + v 31) < (v 32 + v 34)) ↔ ((v 28 + v 31 - v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge337 (v : Vars) : (S v 0 1 4 = S v 1 3 6) ↔ sem8008 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 12 - v 21) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 12 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge338 (v : Vars) : (S v 0 3 6 < S v 0 0 4) ↔ sem2668 v := by
  change ((v 3 + v 6 + v 21) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 6 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge339 (v : Vars) : (S v 0 2 4 < S v 2 3 6) ↔ sem2669 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 17 + v 21)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 17 - v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge340 (v : Vars) : (S v 0 3 4 < S v 3 3 6) ↔ sem2671 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 21 + v 21)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge341 (v : Vars) : (S v 0 4 4 < S v 3 4 6) ↔ sem2673 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 21 + v 24)) ↔ ((2 * v 4 - v 19 - v 21 + v 22 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge342 (v : Vars) : (S v 0 4 5 < S v 3 5 6) ↔ sem2675 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 5 - v 20 - v 21 + v 23 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge343 (v : Vars) : (S v 0 4 6 < S v 3 6 6) ↔ sem2677 v := by
  change ((v 4 + v 6 + v 24) < (v 21 + v 21 + v 27)) ↔ ((v 4 + v 6 - 2 * v 21 + v 24 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge344 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 6)) ↔ sem2679 v := by
  change ((v 28 + v 32) < (v 31 + v 34)) ↔ ((v 28 - v 31 + v 32 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge345 (v : Vars) : (S v 0 1 6 = S v 1 3 4) ↔ sem8010 v := by
  change ((v 1 + v 6 + v 12) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 6 - v 9 - v 10 + v 12 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 9 - v 10 + v 12 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge346 (v : Vars) : (S v 0 3 4 < S v 0 0 6) ↔ sem2684 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 6 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge347 (v : Vars) : (S v 0 2 6 < S v 2 3 4) ↔ sem2685 v := by
  change ((v 2 + v 6 + v 17) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 6 - v 14 - v 15 + v 17 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge348 (v : Vars) : (S v 0 3 6 < S v 3 3 4) ↔ sem2687 v := by
  change ((v 3 + v 6 + v 21) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 6 - v 18 - 2 * v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge349 (v : Vars) : (S v 0 4 6 < S v 3 4 4) ↔ sem2689 v := by
  change ((v 4 + v 6 + v 24) < (v 19 + v 19 + v 22)) ↔ ((v 4 + v 6 - 2 * v 19 - v 22 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge350 (v : Vars) : (S v 0 5 6 < S v 3 4 5) ↔ sem2691 v := by
  change ((v 5 + v 6 + v 26) < (v 19 + v 20 + v 23)) ↔ ((v 5 + v 6 - v 19 - v 20 - v 23 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge351 (v : Vars) : (S v 0 6 6 < S v 3 4 6) ↔ sem2693 v := by
  change ((v 6 + v 6 + v 27) < (v 19 + v 21 + v 24)) ↔ ((2 * v 6 - v 19 - v 21 - v 24 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge352 (v : Vars) : ((L v 0 + L v 6) < (L v 3 + L v 4)) ↔ sem2695 v := by
  change ((v 28 + v 34) < (v 31 + v 32)) ↔ ((v 28 - v 31 - v 32 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge353 (v : Vars) : (S v 0 0 6 < S v 0 3 4) ↔ sem2683 v := by
  change ((v 0 + v 6 + v 6) < (v 3 + v 4 + v 19)) ↔ ((v 0 - v 3 - v 4 + 2 * v 6 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge354 (v : Vars) : (S v 2 3 4 < S v 0 2 6) ↔ sem2686 v := by
  change ((v 14 + v 15 + v 19) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 14 - v 15 + v 17 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge355 (v : Vars) : (S v 3 3 4 < S v 0 3 6) ↔ sem2688 v := by
  change ((v 18 + v 19 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 18 - 2 * v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge356 (v : Vars) : (S v 3 4 4 < S v 0 4 6) ↔ sem2690 v := by
  change ((v 19 + v 19 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 19 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge357 (v : Vars) : (S v 3 4 5 < S v 0 5 6) ↔ sem2692 v := by
  change ((v 19 + v 20 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 19 - v 20 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge358 (v : Vars) : (S v 3 4 6 < S v 0 6 6) ↔ sem2694 v := by
  change ((v 19 + v 21 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 19 - v 21 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge359 (v : Vars) : ((L v 3 + L v 4) < (L v 0 + L v 6)) ↔ sem2696 v := by
  change ((v 31 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 31 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34293612544
