module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge240 (v : Vars) : (S v 1 3 6 < S v 0 6 6) ↔ sem2246 v := by
  change ((v 9 + v 12 + v 21) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 9 - v 12 - v 21 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge241 (v : Vars) : ((L v 1 + L v 3) < (L v 0 + L v 6)) ↔ sem2248 v := by
  change ((v 29 + v 31) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 31 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge242 (v : Vars) : (S v 0 3 6 = S v 1 2 3) ↔ sem7989 v := by
  change ((v 3 + v 6 + v 21) = (v 8 + v 9 + v 14)) ↔ ¬ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 8 - v 9 - v 14 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge243 (v : Vars) : (S v 0 0 6 < S v 0 1 2) ↔ sem2251 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 2 + v 8)) ↔ ((v 0 - v 1 - v 2 + 2 * v 6 - v 8) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge244 (v : Vars) : (S v 0 1 6 < S v 1 1 2) ↔ sem2253 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 8 + v 8)) ↔ ((v 1 + v 6 - v 7 - 2 * v 8 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge245 (v : Vars) : (S v 0 2 6 < S v 1 2 2) ↔ sem2255 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 8 + v 13)) ↔ ((v 2 + v 6 - 2 * v 8 - v 13 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge246 (v : Vars) : (S v 1 2 4 < S v 0 4 6) ↔ sem2258 v := by
  change ((v 8 + v 10 + v 15) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 8 - v 10 - v 15 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge247 (v : Vars) : (S v 1 2 5 < S v 0 5 6) ↔ sem2260 v := by
  change ((v 8 + v 11 + v 16) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 8 - v 11 - v 16 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge248 (v : Vars) : (S v 1 2 6 < S v 0 6 6) ↔ sem2262 v := by
  change ((v 8 + v 12 + v 17) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 8 - v 12 - v 17 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge249 (v : Vars) : ((L v 1 + L v 2) < (L v 0 + L v 6)) ↔ sem2264 v := by
  change ((v 29 + v 30) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 30 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge250 (v : Vars) : (S v 0 3 6 = S v 1 2 6) ↔ sem7991 v := by
  change ((v 3 + v 6 + v 21) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 3 + v 6 - v 8 - v 12 - v 17 + v 21) < 0) ∧ ¬ (0 < (v 3 + v 6 - v 8 - v 12 - v 17 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge251 (v : Vars) : (S v 0 3 5 < S v 1 2 5) ↔ sem2131 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 11 + v 16)) ↔ ((v 3 + v 5 - v 8 - v 11 - v 16 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge252 (v : Vars) : (S v 0 1 5 = S v 0 2 4) ↔ sem7994 v := by
  change ((v 1 + v 5 + v 11) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge253 (v : Vars) : (S v 1 2 4 < S v 1 1 5) ↔ sem2268 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge254 (v : Vars) : (S v 2 2 4 < S v 1 2 5) ↔ sem2270 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge255 (v : Vars) : (S v 2 3 4 < S v 1 3 5) ↔ sem2272 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge256 (v : Vars) : (S v 2 4 4 < S v 1 4 5) ↔ sem2274 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge257 (v : Vars) : (S v 2 4 5 < S v 1 5 5) ↔ sem2276 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge258 (v : Vars) : (S v 2 4 6 < S v 1 5 6) ↔ sem2278 v := by
  change ((v 15 + v 17 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge259 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 5)) ↔ sem2280 v := by
  change ((v 30 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge260 (v : Vars) : (S v 0 1 5 = S v 1 2 4) ↔ sem7996 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge261 (v : Vars) : (S v 0 0 5 < S v 0 2 4) ↔ sem2283 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 5 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge262 (v : Vars) : (S v 2 2 4 < S v 0 2 5) ↔ sem2286 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge263 (v : Vars) : (S v 2 3 4 < S v 0 3 5) ↔ sem2288 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge264 (v : Vars) : (S v 2 4 4 < S v 0 4 5) ↔ sem2290 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge265 (v : Vars) : (S v 2 4 5 < S v 0 5 5) ↔ sem2292 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge266 (v : Vars) : (S v 2 4 6 < S v 0 5 6) ↔ sem2294 v := by
  change ((v 15 + v 17 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge267 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 5)) ↔ sem2296 v := by
  change ((v 30 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge268 (v : Vars) : (S v 0 2 5 = S v 1 2 4) ↔ sem7998 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge269 (v : Vars) : (S v 0 0 5 < S v 0 1 4) ↔ sem2299 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 5 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge270 (v : Vars) : (S v 0 1 5 < S v 1 1 4) ↔ sem2301 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 5 - v 7 - 2 * v 10 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge271 (v : Vars) : (S v 1 3 4 < S v 0 3 5) ↔ sem2304 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge272 (v : Vars) : (S v 1 4 4 < S v 0 4 5) ↔ sem2306 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 10 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge273 (v : Vars) : (S v 1 4 5 < S v 0 5 5) ↔ sem2308 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 10 - v 11 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge274 (v : Vars) : (S v 1 4 6 < S v 0 5 6) ↔ sem2310 v := by
  change ((v 10 + v 12 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge275 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 5)) ↔ sem2312 v := by
  change ((v 29 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge276 (v : Vars) : (S v 0 4 5 = S v 1 2 4) ↔ sem8000 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge277 (v : Vars) : (S v 0 3 5 < S v 1 2 3) ↔ sem2185 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge278 (v : Vars) : (S v 0 4 5 = S v 1 2 5) ↔ sem8002 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge279 (v : Vars) : (S v 0 3 4 < S v 1 2 3) ↔ sem2105 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge280 (v : Vars) : (S v 0 4 4 < S v 1 2 4) ↔ sem2113 v := by
  change ((v 4 + v 4 + v 22) < (v 8 + v 10 + v 15)) ↔ ((2 * v 4 - v 8 - v 10 - v 15 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge281 (v : Vars) : (S v 0 1 6 = S v 0 2 4) ↔ sem8005 v := by
  change ((v 1 + v 6 + v 12) = (v 2 + v 4 + v 15)) ↔ ¬ ((v 1 - v 2 - v 4 + v 6 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 - v 2 - v 4 + v 6 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge282 (v : Vars) : (S v 1 2 4 < S v 1 1 6) ↔ sem2316 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 12 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge283 (v : Vars) : (S v 2 2 4 < S v 1 2 6) ↔ sem2318 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge284 (v : Vars) : (S v 2 3 4 < S v 1 3 6) ↔ sem2320 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge285 (v : Vars) : (S v 2 4 4 < S v 1 4 6) ↔ sem2322 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge286 (v : Vars) : (S v 2 4 5 < S v 1 5 6) ↔ sem2324 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge287 (v : Vars) : (S v 2 4 6 < S v 1 6 6) ↔ sem2326 v := by
  change ((v 15 + v 17 + v 24) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge288 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 6)) ↔ sem2328 v := by
  change ((v 30 + v 32) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge289 (v : Vars) : (S v 0 1 6 = S v 1 2 4) ↔ sem8007 v := by
  change ((v 1 + v 6 + v 12) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 6 - v 8 - v 10 + v 12 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 8 - v 10 + v 12 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge290 (v : Vars) : (S v 0 0 6 < S v 0 2 4) ↔ sem2331 v := by
  change ((v 0 + v 6 + v 6) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 6 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge291 (v : Vars) : (S v 2 2 4 < S v 0 2 6) ↔ sem2334 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 13 - 2 * v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge292 (v : Vars) : (S v 2 3 4 < S v 0 3 6) ↔ sem2336 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 14 - v 15 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge293 (v : Vars) : (S v 2 4 4 < S v 0 4 6) ↔ sem2338 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 15 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge294 (v : Vars) : (S v 2 4 5 < S v 0 5 6) ↔ sem2340 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 16 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge295 (v : Vars) : (S v 2 4 6 < S v 0 6 6) ↔ sem2342 v := by
  change ((v 15 + v 17 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 15 - v 17 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge296 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 6)) ↔ sem2344 v := by
  change ((v 30 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 30 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge297 (v : Vars) : (S v 0 2 6 = S v 1 2 4) ↔ sem8009 v := by
  change ((v 2 + v 6 + v 17) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0) ∧ ¬ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge298 (v : Vars) : (S v 0 0 6 < S v 0 1 4) ↔ sem2347 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 6 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge299 (v : Vars) : (S v 0 1 6 < S v 1 1 4) ↔ sem2349 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 6 - v 7 - 2 * v 10 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge300 (v : Vars) : (S v 1 3 4 < S v 0 3 6) ↔ sem2352 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 10 - v 19 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge301 (v : Vars) : (S v 1 4 4 < S v 0 4 6) ↔ sem2354 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - 2 * v 10 - v 22 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge302 (v : Vars) : (S v 1 4 5 < S v 0 5 6) ↔ sem2356 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge303 (v : Vars) : (S v 1 4 6 < S v 0 6 6) ↔ sem2358 v := by
  change ((v 10 + v 12 + v 24) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 10 - v 12 - v 24 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge304 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 6)) ↔ sem2360 v := by
  change ((v 29 + v 32) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 32 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge305 (v : Vars) : (S v 0 4 6 = S v 1 2 4) ↔ sem8011 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 6 - v 8 - v 10 - v 15 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 10 - v 15 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge306 (v : Vars) : (S v 0 3 6 < S v 1 2 3) ↔ sem2249 v := by
  change ((v 3 + v 6 + v 21) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 6 - v 8 - v 9 - v 14 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge307 (v : Vars) : (S v 0 4 6 = S v 1 2 6) ↔ sem8013 v := by
  change ((v 4 + v 6 + v 24) = (v 8 + v 12 + v 17)) ↔ ¬ ((v 4 + v 6 - v 8 - v 12 - v 17 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 8 - v 12 - v 17 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge308 (v : Vars) : (S v 0 4 5 < S v 1 2 5) ↔ sem2115 v := by
  change ((v 4 + v 5 + v 23) < (v 8 + v 11 + v 16)) ↔ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge309 (v : Vars) : (S v 0 1 3 = S v 0 4 5) ↔ sem8052 v := by
  change ((v 1 + v 3 + v 9) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 + v 3 - v 4 - v 5 + v 9 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 - v 4 - v 5 + v 9 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge310 (v : Vars) : (S v 1 1 3 < S v 1 4 5) ↔ sem2571 v := by
  change ((v 7 + v 9 + v 9) < (v 10 + v 11 + v 23)) ↔ ((v 7 + 2 * v 9 - v 10 - v 11 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge311 (v : Vars) : (S v 1 2 3 < S v 2 4 5) ↔ sem2573 v := by
  change ((v 8 + v 9 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 9 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge312 (v : Vars) : (S v 1 3 3 < S v 3 4 5) ↔ sem2575 v := by
  change ((v 9 + v 9 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 9 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge313 (v : Vars) : (S v 1 3 4 < S v 4 4 5) ↔ sem2577 v := by
  change ((v 9 + v 10 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 9 + v 10 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge314 (v : Vars) : (S v 1 3 5 < S v 4 5 5) ↔ sem2579 v := by
  change ((v 9 + v 11 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 9 + v 11 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge315 (v : Vars) : (S v 1 3 6 < S v 4 5 6) ↔ sem2581 v := by
  change ((v 9 + v 12 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 9 + v 12 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge316 (v : Vars) : ((L v 1 + L v 3) < (L v 4 + L v 5)) ↔ sem2583 v := by
  change ((v 29 + v 31) < (v 32 + v 33)) ↔ ((v 29 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge317 (v : Vars) : (S v 0 1 4 = S v 0 3 5) ↔ sem8054 v := by
  change ((v 1 + v 4 + v 10) = (v 3 + v 5 + v 20)) ↔ ¬ ((v 1 - v 3 + v 4 - v 5 + v 10 - v 20) < 0) ∧ ¬ (0 < (v 1 - v 3 + v 4 - v 5 + v 10 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge318 (v : Vars) : (S v 1 1 4 < S v 1 3 5) ↔ sem2587 v := by
  change ((v 7 + v 10 + v 10) < (v 9 + v 11 + v 20)) ↔ ((v 7 - v 9 + 2 * v 10 - v 11 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge319 (v : Vars) : (S v 1 2 4 < S v 2 3 5) ↔ sem2589 v := by
  change ((v 8 + v 10 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 8 + v 10 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge320 (v : Vars) : (S v 1 3 4 < S v 3 3 5) ↔ sem2591 v := by
  change ((v 9 + v 10 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 9 + v 10 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge321 (v : Vars) : (S v 1 4 4 < S v 3 4 5) ↔ sem2593 v := by
  change ((v 10 + v 10 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 10 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge322 (v : Vars) : (S v 1 4 5 < S v 3 5 5) ↔ sem2595 v := by
  change ((v 10 + v 11 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 10 + v 11 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge323 (v : Vars) : (S v 1 4 6 < S v 3 5 6) ↔ sem2597 v := by
  change ((v 10 + v 12 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 10 + v 12 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge324 (v : Vars) : ((L v 1 + L v 4) < (L v 3 + L v 5)) ↔ sem2599 v := by
  change ((v 29 + v 32) < (v 31 + v 33)) ↔ ((v 29 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge325 (v : Vars) : (S v 0 1 5 = S v 0 3 4) ↔ sem8056 v := by
  change ((v 1 + v 5 + v 11) = (v 3 + v 4 + v 19)) ↔ ¬ ((v 1 - v 3 - v 4 + v 5 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge326 (v : Vars) : (S v 1 1 5 < S v 1 3 4) ↔ sem2603 v := by
  change ((v 7 + v 11 + v 11) < (v 9 + v 10 + v 19)) ↔ ((v 7 - v 9 - v 10 + 2 * v 11 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge327 (v : Vars) : (S v 1 2 5 < S v 2 3 4) ↔ sem2605 v := by
  change ((v 8 + v 11 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 8 + v 11 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge328 (v : Vars) : (S v 1 3 5 < S v 3 3 4) ↔ sem2607 v := by
  change ((v 9 + v 11 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 9 + v 11 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge329 (v : Vars) : (S v 1 4 5 < S v 3 4 4) ↔ sem2609 v := by
  change ((v 10 + v 11 + v 23) < (v 19 + v 19 + v 22)) ↔ ((v 10 + v 11 - 2 * v 19 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge330 (v : Vars) : (S v 1 5 5 < S v 3 4 5) ↔ sem2611 v := by
  change ((v 11 + v 11 + v 25) < (v 19 + v 20 + v 23)) ↔ ((2 * v 11 - v 19 - v 20 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge331 (v : Vars) : (S v 1 5 6 < S v 3 4 6) ↔ sem2613 v := by
  change ((v 11 + v 12 + v 26) < (v 19 + v 21 + v 24)) ↔ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge332 (v : Vars) : ((L v 1 + L v 5) < (L v 3 + L v 4)) ↔ sem2615 v := by
  change ((v 29 + v 33) < (v 31 + v 32)) ↔ ((v 29 - v 31 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge333 (v : Vars) : (S v 1 3 4 < S v 1 1 5) ↔ sem2604 v := by
  change ((v 9 + v 10 + v 19) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 - v 10 + 2 * v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge334 (v : Vars) : (S v 2 3 4 < S v 1 2 5) ↔ sem2606 v := by
  change ((v 14 + v 15 + v 19) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 14 - v 15 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge335 (v : Vars) : (S v 3 3 4 < S v 1 3 5) ↔ sem2608 v := by
  change ((v 18 + v 19 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 18 - 2 * v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge336 (v : Vars) : (S v 3 4 4 < S v 1 4 5) ↔ sem2610 v := by
  change ((v 19 + v 19 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 19 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge337 (v : Vars) : (S v 3 4 5 < S v 1 5 5) ↔ sem2612 v := by
  change ((v 19 + v 20 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 19 - v 20 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge338 (v : Vars) : (S v 3 4 6 < S v 1 5 6) ↔ sem2614 v := by
  change ((v 19 + v 21 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge339 (v : Vars) : ((L v 3 + L v 4) < (L v 1 + L v 5)) ↔ sem2616 v := by
  change ((v 31 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 31 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge340 (v : Vars) : (S v 0 1 3 = S v 1 4 5) ↔ sem8059 v := by
  change ((v 1 + v 3 + v 9) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 3 + v 9 - v 10 - v 11 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 3 + v 9 - v 10 - v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge341 (v : Vars) : (S v 0 4 5 < S v 0 0 3) ↔ sem2620 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 3 + v 3)) ↔ (0 < (v 0 + 2 * v 3 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge342 (v : Vars) : (S v 0 2 3 < S v 2 4 5) ↔ sem2621 v := by
  change ((v 2 + v 3 + v 14) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 3 + v 14 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge343 (v : Vars) : (S v 0 3 3 < S v 3 4 5) ↔ sem2623 v := by
  change ((v 3 + v 3 + v 18) < (v 19 + v 20 + v 23)) ↔ ((2 * v 3 + v 18 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge344 (v : Vars) : (S v 0 3 4 < S v 4 4 5) ↔ sem2625 v := by
  change ((v 3 + v 4 + v 19) < (v 22 + v 23 + v 23)) ↔ ((v 3 + v 4 + v 19 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge345 (v : Vars) : (S v 0 3 5 < S v 4 5 5) ↔ sem2627 v := by
  change ((v 3 + v 5 + v 20) < (v 23 + v 23 + v 25)) ↔ ((v 3 + v 5 + v 20 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge346 (v : Vars) : (S v 0 3 6 < S v 4 5 6) ↔ sem2629 v := by
  change ((v 3 + v 6 + v 21) < (v 23 + v 24 + v 26)) ↔ ((v 3 + v 6 + v 21 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge347 (v : Vars) : ((L v 0 + L v 3) < (L v 4 + L v 5)) ↔ sem2631 v := by
  change ((v 28 + v 31) < (v 32 + v 33)) ↔ ((v 28 + v 31 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge348 (v : Vars) : (S v 0 1 4 = S v 1 3 5) ↔ sem8061 v := by
  change ((v 1 + v 4 + v 10) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 1 + v 4 - v 9 + v 10 - v 11 - v 20) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 9 + v 10 - v 11 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge349 (v : Vars) : (S v 0 3 5 < S v 0 0 4) ↔ sem2636 v := by
  change ((v 3 + v 5 + v 20) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 3 + 2 * v 4 - v 5 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge350 (v : Vars) : (S v 0 2 4 < S v 2 3 5) ↔ sem2637 v := by
  change ((v 2 + v 4 + v 15) < (v 14 + v 16 + v 20)) ↔ ((v 2 + v 4 - v 14 + v 15 - v 16 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge351 (v : Vars) : (S v 0 3 4 < S v 3 3 5) ↔ sem2639 v := by
  change ((v 3 + v 4 + v 19) < (v 18 + v 20 + v 20)) ↔ ((v 3 + v 4 - v 18 + v 19 - 2 * v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge352 (v : Vars) : (S v 0 4 4 < S v 3 4 5) ↔ sem2641 v := by
  change ((v 4 + v 4 + v 22) < (v 19 + v 20 + v 23)) ↔ ((2 * v 4 - v 19 - v 20 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge353 (v : Vars) : (S v 0 4 5 < S v 3 5 5) ↔ sem2643 v := by
  change ((v 4 + v 5 + v 23) < (v 20 + v 20 + v 25)) ↔ ((v 4 + v 5 - 2 * v 20 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge354 (v : Vars) : (S v 0 4 6 < S v 3 5 6) ↔ sem2645 v := by
  change ((v 4 + v 6 + v 24) < (v 20 + v 21 + v 26)) ↔ ((v 4 + v 6 - v 20 - v 21 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge355 (v : Vars) : ((L v 0 + L v 4) < (L v 3 + L v 5)) ↔ sem2647 v := by
  change ((v 28 + v 32) < (v 31 + v 33)) ↔ ((v 28 - v 31 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge356 (v : Vars) : (S v 0 1 5 = S v 1 3 4) ↔ sem8063 v := by
  change ((v 1 + v 5 + v 11) = (v 9 + v 10 + v 19)) ↔ ¬ ((v 1 + v 5 - v 9 - v 10 + v 11 - v 19) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 9 - v 10 + v 11 - v 19))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge357 (v : Vars) : (S v 0 3 4 < S v 0 0 5) ↔ sem2652 v := by
  change ((v 3 + v 4 + v 19) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 3 - v 4 + 2 * v 5 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge358 (v : Vars) : (S v 0 2 5 < S v 2 3 4) ↔ sem2653 v := by
  change ((v 2 + v 5 + v 16) < (v 14 + v 15 + v 19)) ↔ ((v 2 + v 5 - v 14 - v 15 + v 16 - v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge359 (v : Vars) : (S v 0 3 5 < S v 3 3 4) ↔ sem2655 v := by
  change ((v 3 + v 5 + v 20) < (v 18 + v 19 + v 19)) ↔ ((v 3 + v 5 - v 18 - 2 * v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
