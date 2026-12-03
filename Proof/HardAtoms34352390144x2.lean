module

public import Proof.HardSem34352390144
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34352390144
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge240 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 4)) ↔ sem2311 v := by
  change ((v 29 + v 33) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge241 (v : Vars) : (S v 1 2 4 < S v 1 1 5) ↔ sem2300 v := by
  change ((v 8 + v 10 + v 15) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 - v 10 + 2 * v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge242 (v : Vars) : (S v 2 2 4 < S v 1 2 5) ↔ sem2302 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge243 (v : Vars) : (S v 2 3 4 < S v 1 3 5) ↔ sem2304 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge244 (v : Vars) : (S v 2 4 4 < S v 1 4 5) ↔ sem2306 v := by
  change ((v 15 + v 15 + v 22) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge245 (v : Vars) : (S v 2 4 5 < S v 1 5 5) ↔ sem2308 v := by
  change ((v 15 + v 16 + v 23) < (v 11 + v 11 + v 25)) ↔ (0 < (2 * v 11 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge246 (v : Vars) : (S v 2 4 6 < S v 1 5 6) ↔ sem2310 v := by
  change ((v 15 + v 17 + v 24) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge247 (v : Vars) : ((L v 2 + L v 4) < (L v 1 + L v 5)) ↔ sem2312 v := by
  change ((v 30 + v 32) < (v 29 + v 33)) ↔ (0 < (v 29 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge248 (v : Vars) : (S v 0 1 2 = S v 1 4 5) ↔ sem8001 v := by
  change ((v 1 + v 2 + v 8) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 2 + v 8 - v 10 - v 11 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 10 - v 11 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge249 (v : Vars) : (S v 0 4 5 < S v 0 0 2) ↔ sem2316 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 + 2 * v 2 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge250 (v : Vars) : (S v 0 2 2 < S v 2 4 5) ↔ sem2317 v := by
  change ((v 2 + v 2 + v 13) < (v 15 + v 16 + v 23)) ↔ ((2 * v 2 + v 13 - v 15 - v 16 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge251 (v : Vars) : (S v 0 2 3 < S v 3 4 5) ↔ sem2319 v := by
  change ((v 2 + v 3 + v 14) < (v 19 + v 20 + v 23)) ↔ ((v 2 + v 3 + v 14 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge252 (v : Vars) : (S v 0 2 4 < S v 4 4 5) ↔ sem2321 v := by
  change ((v 2 + v 4 + v 15) < (v 22 + v 23 + v 23)) ↔ ((v 2 + v 4 + v 15 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge253 (v : Vars) : (S v 0 2 5 < S v 4 5 5) ↔ sem2323 v := by
  change ((v 2 + v 5 + v 16) < (v 23 + v 23 + v 25)) ↔ ((v 2 + v 5 + v 16 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge254 (v : Vars) : (S v 0 2 6 < S v 4 5 6) ↔ sem2325 v := by
  change ((v 2 + v 6 + v 17) < (v 23 + v 24 + v 26)) ↔ ((v 2 + v 6 + v 17 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge255 (v : Vars) : ((L v 0 + L v 2) < (L v 4 + L v 5)) ↔ sem2327 v := by
  change ((v 28 + v 30) < (v 32 + v 33)) ↔ ((v 28 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge256 (v : Vars) : (S v 0 1 4 = S v 1 2 5) ↔ sem8003 v := by
  change ((v 1 + v 4 + v 10) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 1 + v 4 - v 8 + v 10 - v 11 - v 16) < 0) ∧ ¬ (0 < (v 1 + v 4 - v 8 + v 10 - v 11 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge257 (v : Vars) : (S v 0 2 5 < S v 0 0 4) ↔ sem2332 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 2 + 2 * v 4 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge258 (v : Vars) : (S v 0 2 4 < S v 2 2 5) ↔ sem2333 v := by
  change ((v 2 + v 4 + v 15) < (v 13 + v 16 + v 16)) ↔ ((v 2 + v 4 - v 13 + v 15 - 2 * v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge259 (v : Vars) : (S v 0 3 4 < S v 2 3 5) ↔ sem2335 v := by
  change ((v 3 + v 4 + v 19) < (v 14 + v 16 + v 20)) ↔ ((v 3 + v 4 - v 14 - v 16 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge260 (v : Vars) : (S v 0 4 4 < S v 2 4 5) ↔ sem2337 v := by
  change ((v 4 + v 4 + v 22) < (v 15 + v 16 + v 23)) ↔ ((2 * v 4 - v 15 - v 16 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge261 (v : Vars) : (S v 0 4 5 < S v 2 5 5) ↔ sem2339 v := by
  change ((v 4 + v 5 + v 23) < (v 16 + v 16 + v 25)) ↔ ((v 4 + v 5 - 2 * v 16 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge262 (v : Vars) : (S v 0 4 6 < S v 2 5 6) ↔ sem2341 v := by
  change ((v 4 + v 6 + v 24) < (v 16 + v 17 + v 26)) ↔ ((v 4 + v 6 - v 16 - v 17 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge263 (v : Vars) : ((L v 0 + L v 4) < (L v 2 + L v 5)) ↔ sem2343 v := by
  change ((v 28 + v 32) < (v 30 + v 33)) ↔ ((v 28 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge264 (v : Vars) : (S v 0 1 5 = S v 1 2 4) ↔ sem8005 v := by
  change ((v 1 + v 5 + v 11) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 1 + v 5 - v 8 - v 10 + v 11 - v 15) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 8 - v 10 + v 11 - v 15))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge265 (v : Vars) : (S v 0 2 4 < S v 0 0 5) ↔ sem2348 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 2 - v 4 + 2 * v 5 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge266 (v : Vars) : (S v 0 2 5 < S v 2 2 4) ↔ sem2349 v := by
  change ((v 2 + v 5 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 2 + v 5 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge267 (v : Vars) : (S v 0 3 5 < S v 2 3 4) ↔ sem2351 v := by
  change ((v 3 + v 5 + v 20) < (v 14 + v 15 + v 19)) ↔ ((v 3 + v 5 - v 14 - v 15 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge268 (v : Vars) : (S v 0 4 5 < S v 2 4 4) ↔ sem2353 v := by
  change ((v 4 + v 5 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 4 + v 5 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge269 (v : Vars) : (S v 0 5 5 < S v 2 4 5) ↔ sem2355 v := by
  change ((v 5 + v 5 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 5 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge270 (v : Vars) : (S v 0 5 6 < S v 2 4 6) ↔ sem2357 v := by
  change ((v 5 + v 6 + v 26) < (v 15 + v 17 + v 24)) ↔ ((v 5 + v 6 - v 15 - v 17 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge271 (v : Vars) : ((L v 0 + L v 5) < (L v 2 + L v 4)) ↔ sem2359 v := by
  change ((v 28 + v 33) < (v 30 + v 32)) ↔ ((v 28 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge272 (v : Vars) : (S v 0 0 5 < S v 0 2 4) ↔ sem2347 v := by
  change ((v 0 + v 5 + v 5) < (v 2 + v 4 + v 15)) ↔ ((v 0 - v 2 - v 4 + 2 * v 5 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge273 (v : Vars) : (S v 2 2 4 < S v 0 2 5) ↔ sem2350 v := by
  change ((v 13 + v 15 + v 15) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 13 - 2 * v 15 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge274 (v : Vars) : (S v 2 3 4 < S v 0 3 5) ↔ sem2352 v := by
  change ((v 14 + v 15 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 14 - v 15 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge275 (v : Vars) : (S v 2 4 4 < S v 0 4 5) ↔ sem2354 v := by
  change ((v 15 + v 15 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 15 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge276 (v : Vars) : (S v 2 4 5 < S v 0 5 5) ↔ sem2356 v := by
  change ((v 15 + v 16 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 15 - v 16 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge277 (v : Vars) : (S v 2 4 6 < S v 0 5 6) ↔ sem2358 v := by
  change ((v 15 + v 17 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 15 - v 17 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge278 (v : Vars) : ((L v 2 + L v 4) < (L v 0 + L v 5)) ↔ sem2360 v := by
  change ((v 30 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 30 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge279 (v : Vars) : (S v 0 1 2 = S v 2 4 5) ↔ sem8008 v := by
  change ((v 1 + v 2 + v 8) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 1 + v 2 + v 8 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 2 + v 8 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge280 (v : Vars) : (S v 0 4 5 < S v 0 0 1) ↔ sem2364 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge281 (v : Vars) : (S v 1 4 5 < S v 0 1 1) ↔ sem2366 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge282 (v : Vars) : (S v 0 1 3 < S v 3 4 5) ↔ sem2367 v := by
  change ((v 1 + v 3 + v 9) < (v 19 + v 20 + v 23)) ↔ ((v 1 + v 3 + v 9 - v 19 - v 20 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge283 (v : Vars) : (S v 0 1 4 < S v 4 4 5) ↔ sem2369 v := by
  change ((v 1 + v 4 + v 10) < (v 22 + v 23 + v 23)) ↔ ((v 1 + v 4 + v 10 - v 22 - 2 * v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge284 (v : Vars) : (S v 0 1 5 < S v 4 5 5) ↔ sem2371 v := by
  change ((v 1 + v 5 + v 11) < (v 23 + v 23 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge285 (v : Vars) : (S v 0 1 6 < S v 4 5 6) ↔ sem2373 v := by
  change ((v 1 + v 6 + v 12) < (v 23 + v 24 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge286 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 5)) ↔ sem2375 v := by
  change ((v 28 + v 29) < (v 32 + v 33)) ↔ ((v 28 + v 29 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge287 (v : Vars) : (S v 0 2 4 = S v 1 2 5) ↔ sem8010 v := by
  change ((v 2 + v 4 + v 15) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 2 + v 4 - v 8 - v 11 + v 15 - v 16) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 8 - v 11 + v 15 - v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge288 (v : Vars) : (S v 0 1 5 < S v 0 0 4) ↔ sem2380 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge289 (v : Vars) : (S v 1 1 5 < S v 0 1 4) ↔ sem2382 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge290 (v : Vars) : (S v 0 3 4 < S v 1 3 5) ↔ sem2383 v := by
  change ((v 3 + v 4 + v 19) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 4 - v 9 - v 11 + v 19 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge291 (v : Vars) : (S v 0 4 4 < S v 1 4 5) ↔ sem2385 v := by
  change ((v 4 + v 4 + v 22) < (v 10 + v 11 + v 23)) ↔ ((2 * v 4 - v 10 - v 11 + v 22 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge292 (v : Vars) : (S v 0 4 5 < S v 1 5 5) ↔ sem2387 v := by
  change ((v 4 + v 5 + v 23) < (v 11 + v 11 + v 25)) ↔ ((v 4 + v 5 - 2 * v 11 + v 23 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge293 (v : Vars) : (S v 0 4 6 < S v 1 5 6) ↔ sem2389 v := by
  change ((v 4 + v 6 + v 24) < (v 11 + v 12 + v 26)) ↔ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge294 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 5)) ↔ sem2391 v := by
  change ((v 28 + v 32) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge295 (v : Vars) : (S v 0 2 5 = S v 1 2 4) ↔ sem8012 v := by
  change ((v 2 + v 5 + v 16) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 2 + v 5 - v 8 - v 10 - v 15 + v 16) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 8 - v 10 - v 15 + v 16))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge296 (v : Vars) : (S v 0 1 4 < S v 0 0 5) ↔ sem2396 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 4 + 2 * v 5 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge297 (v : Vars) : (S v 1 1 4 < S v 0 1 5) ↔ sem2398 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 10 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge298 (v : Vars) : (S v 0 3 5 < S v 1 3 4) ↔ sem2399 v := by
  change ((v 3 + v 5 + v 20) < (v 9 + v 10 + v 19)) ↔ ((v 3 + v 5 - v 9 - v 10 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge299 (v : Vars) : (S v 0 4 5 < S v 1 4 4) ↔ sem2401 v := by
  change ((v 4 + v 5 + v 23) < (v 10 + v 10 + v 22)) ↔ ((v 4 + v 5 - 2 * v 10 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge300 (v : Vars) : (S v 0 5 5 < S v 1 4 5) ↔ sem2403 v := by
  change ((v 5 + v 5 + v 25) < (v 10 + v 11 + v 23)) ↔ ((2 * v 5 - v 10 - v 11 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge301 (v : Vars) : (S v 0 5 6 < S v 1 4 6) ↔ sem2405 v := by
  change ((v 5 + v 6 + v 26) < (v 10 + v 12 + v 24)) ↔ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge302 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 4)) ↔ sem2407 v := by
  change ((v 28 + v 33) < (v 29 + v 32)) ↔ ((v 28 - v 29 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge303 (v : Vars) : (S v 0 0 5 < S v 0 1 4) ↔ sem2395 v := by
  change ((v 0 + v 5 + v 5) < (v 1 + v 4 + v 10)) ↔ ((v 0 - v 1 - v 4 + 2 * v 5 - v 10) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge304 (v : Vars) : (S v 0 1 5 < S v 1 1 4) ↔ sem2397 v := by
  change ((v 1 + v 5 + v 11) < (v 7 + v 10 + v 10)) ↔ ((v 1 + v 5 - v 7 - 2 * v 10 + v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge305 (v : Vars) : (S v 1 3 4 < S v 0 3 5) ↔ sem2400 v := by
  change ((v 9 + v 10 + v 19) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 10 - v 19 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge306 (v : Vars) : (S v 1 4 4 < S v 0 4 5) ↔ sem2402 v := by
  change ((v 10 + v 10 + v 22) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 10 - v 22 + v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge307 (v : Vars) : (S v 1 4 5 < S v 0 5 5) ↔ sem2404 v := by
  change ((v 10 + v 11 + v 23) < (v 5 + v 5 + v 25)) ↔ (0 < (2 * v 5 - v 10 - v 11 - v 23 + v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge308 (v : Vars) : (S v 1 4 6 < S v 0 5 6) ↔ sem2406 v := by
  change ((v 10 + v 12 + v 24) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge309 (v : Vars) : ((L v 1 + L v 4) < (L v 0 + L v 5)) ↔ sem2408 v := by
  change ((v 29 + v 32) < (v 28 + v 33)) ↔ (0 < (v 28 - v 29 - v 32 + v 33))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge310 (v : Vars) : (S v 0 1 4 = S v 2 4 5) ↔ sem8015 v := by
  change ((v 1 + v 4 + v 10) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 1 + v 4 + v 10 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge311 (v : Vars) : (S v 0 2 5 < S v 0 0 1) ↔ sem2412 v := by
  change ((v 2 + v 5 + v 16) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 5 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge312 (v : Vars) : (S v 1 2 5 < S v 0 1 1) ↔ sem2414 v := by
  change ((v 8 + v 11 + v 16) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge313 (v : Vars) : (S v 2 2 5 < S v 0 1 2) ↔ sem2416 v := by
  change ((v 13 + v 16 + v 16) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge314 (v : Vars) : (S v 2 3 5 < S v 0 1 3) ↔ sem2418 v := by
  change ((v 14 + v 16 + v 20) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge315 (v : Vars) : (S v 0 1 5 < S v 2 5 5) ↔ sem2419 v := by
  change ((v 1 + v 5 + v 11) < (v 16 + v 16 + v 25)) ↔ ((v 1 + v 5 + v 11 - 2 * v 16 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge316 (v : Vars) : (S v 0 1 6 < S v 2 5 6) ↔ sem2421 v := by
  change ((v 1 + v 6 + v 12) < (v 16 + v 17 + v 26)) ↔ ((v 1 + v 6 + v 12 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge317 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 5)) ↔ sem2423 v := by
  change ((v 28 + v 29) < (v 30 + v 33)) ↔ ((v 28 + v 29 - v 30 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge318 (v : Vars) : (S v 0 2 4 = S v 1 4 5) ↔ sem8017 v := by
  change ((v 2 + v 4 + v 15) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 2 + v 4 - v 10 - v 11 + v 15 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 4 - v 10 - v 11 + v 15 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge319 (v : Vars) : (S v 0 1 5 < S v 0 0 2) ↔ sem2428 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge320 (v : Vars) : (S v 1 1 5 < S v 0 1 2) ↔ sem2430 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge321 (v : Vars) : (S v 1 2 5 < S v 0 2 2) ↔ sem2432 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 11 + v 13 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge322 (v : Vars) : (S v 1 3 5 < S v 0 2 3) ↔ sem2434 v := by
  change ((v 9 + v 11 + v 20) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 11 + v 14 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge323 (v : Vars) : (S v 0 2 5 < S v 1 5 5) ↔ sem2435 v := by
  change ((v 2 + v 5 + v 16) < (v 11 + v 11 + v 25)) ↔ ((v 2 + v 5 - 2 * v 11 + v 16 - v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge324 (v : Vars) : (S v 0 2 6 < S v 1 5 6) ↔ sem2437 v := by
  change ((v 2 + v 6 + v 17) < (v 11 + v 12 + v 26)) ↔ ((v 2 + v 6 - v 11 - v 12 + v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge325 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 5)) ↔ sem2439 v := by
  change ((v 28 + v 30) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 30 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge326 (v : Vars) : (S v 0 4 5 = S v 1 2 4) ↔ sem8019 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 10 + v 15)) ↔ ¬ ((v 4 + v 5 - v 8 - v 10 - v 15 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 10 - v 15 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge327 (v : Vars) : (S v 0 1 2 < S v 0 0 5) ↔ sem2188 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 5 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge328 (v : Vars) : (S v 1 1 2 < S v 0 1 5) ↔ sem2190 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 - 2 * v 8 + v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge329 (v : Vars) : (S v 1 2 2 < S v 0 2 5) ↔ sem2192 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - 2 * v 8 - v 13 + v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge330 (v : Vars) : (S v 1 2 3 < S v 0 3 5) ↔ sem2186 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 8 - v 9 - v 14 + v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge331 (v : Vars) : (S v 0 5 5 < S v 1 2 5) ↔ sem2195 v := by
  change ((v 5 + v 5 + v 25) < (v 8 + v 11 + v 16)) ↔ ((2 * v 5 - v 8 - v 11 - v 16 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge332 (v : Vars) : (S v 0 5 6 < S v 1 2 6) ↔ sem2197 v := by
  change ((v 5 + v 6 + v 26) < (v 8 + v 12 + v 17)) ↔ ((v 5 + v 6 - v 8 - v 12 - v 17 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge333 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 2)) ↔ sem2199 v := by
  change ((v 28 + v 33) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge334 (v : Vars) : (S v 0 3 5 < S v 1 2 3) ↔ sem2185 v := by
  change ((v 3 + v 5 + v 20) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 5 - v 8 - v 9 - v 14 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge335 (v : Vars) : (S v 0 1 5 = S v 2 4 5) ↔ sem8022 v := by
  change ((v 1 + v 5 + v 11) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 1 + v 5 + v 11 - v 15 - v 16 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 15 - v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge336 (v : Vars) : (S v 0 2 4 < S v 0 0 1) ↔ sem2444 v := by
  change ((v 2 + v 4 + v 15) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 2 - v 4 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge337 (v : Vars) : (S v 1 2 4 < S v 0 1 1) ↔ sem2446 v := by
  change ((v 8 + v 10 + v 15) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 8 - v 10 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge338 (v : Vars) : (S v 2 2 4 < S v 0 1 2) ↔ sem2448 v := by
  change ((v 13 + v 15 + v 15) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 13 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge339 (v : Vars) : (S v 2 3 4 < S v 0 1 3) ↔ sem2450 v := by
  change ((v 14 + v 15 + v 19) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 14 - v 15 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge340 (v : Vars) : (S v 2 4 4 < S v 0 1 4) ↔ sem2452 v := by
  change ((v 15 + v 15 + v 22) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - 2 * v 15 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge341 (v : Vars) : (S v 0 1 6 < S v 2 4 6) ↔ sem2453 v := by
  change ((v 1 + v 6 + v 12) < (v 15 + v 17 + v 24)) ↔ ((v 1 + v 6 + v 12 - v 15 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge342 (v : Vars) : ((L v 0 + L v 1) < (L v 2 + L v 4)) ↔ sem2455 v := by
  change ((v 28 + v 29) < (v 30 + v 32)) ↔ ((v 28 + v 29 - v 30 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge343 (v : Vars) : (S v 0 2 5 = S v 1 4 5) ↔ sem8024 v := by
  change ((v 2 + v 5 + v 16) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 2 + v 5 - v 10 - v 11 + v 16 - v 23) < 0) ∧ ¬ (0 < (v 2 + v 5 - v 10 - v 11 + v 16 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge344 (v : Vars) : (S v 0 1 4 < S v 0 0 2) ↔ sem2460 v := by
  change ((v 1 + v 4 + v 10) < (v 0 + v 2 + v 2)) ↔ (0 < (v 0 - v 1 + 2 * v 2 - v 4 - v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge345 (v : Vars) : (S v 1 1 4 < S v 0 1 2) ↔ sem2462 v := by
  change ((v 7 + v 10 + v 10) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 7 + v 8 - 2 * v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge346 (v : Vars) : (S v 1 2 4 < S v 0 2 2) ↔ sem2464 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 2 + v 13)) ↔ (0 < (2 * v 2 - v 8 - v 10 + v 13 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge347 (v : Vars) : (S v 1 3 4 < S v 0 2 3) ↔ sem2466 v := by
  change ((v 9 + v 10 + v 19) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 9 - v 10 + v 14 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge348 (v : Vars) : (S v 1 4 4 < S v 0 2 4) ↔ sem2468 v := by
  change ((v 10 + v 10 + v 22) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - 2 * v 10 + v 15 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge349 (v : Vars) : (S v 0 2 6 < S v 1 4 6) ↔ sem2469 v := by
  change ((v 2 + v 6 + v 17) < (v 10 + v 12 + v 24)) ↔ ((v 2 + v 6 - v 10 - v 12 + v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge350 (v : Vars) : ((L v 0 + L v 2) < (L v 1 + L v 4)) ↔ sem2471 v := by
  change ((v 28 + v 30) < (v 29 + v 32)) ↔ ((v 28 - v 29 + v 30 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge351 (v : Vars) : (S v 0 4 5 = S v 1 2 5) ↔ sem8026 v := by
  change ((v 4 + v 5 + v 23) = (v 8 + v 11 + v 16)) ↔ ¬ ((v 4 + v 5 - v 8 - v 11 - v 16 + v 23) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 8 - v 11 - v 16 + v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge352 (v : Vars) : (S v 0 1 2 < S v 0 0 4) ↔ sem2108 v := by
  change ((v 1 + v 2 + v 8) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 - v 2 + 2 * v 4 - v 8))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge353 (v : Vars) : (S v 1 1 2 < S v 0 1 4) ↔ sem2110 v := by
  change ((v 7 + v 8 + v 8) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 - 2 * v 8 + v 10))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge354 (v : Vars) : (S v 1 2 2 < S v 0 2 4) ↔ sem2112 v := by
  change ((v 8 + v 8 + v 13) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - 2 * v 8 - v 13 + v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge355 (v : Vars) : (S v 1 2 3 < S v 0 3 4) ↔ sem2106 v := by
  change ((v 8 + v 9 + v 14) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 8 - v 9 - v 14 + v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge356 (v : Vars) : (S v 0 4 6 < S v 1 2 6) ↔ sem2117 v := by
  change ((v 4 + v 6 + v 24) < (v 8 + v 12 + v 17)) ↔ ((v 4 + v 6 - v 8 - v 12 - v 17 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge357 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 2)) ↔ sem2119 v := by
  change ((v 28 + v 32) < (v 29 + v 30)) ↔ ((v 28 - v 29 - v 30 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge358 (v : Vars) : (S v 0 3 4 < S v 1 2 3) ↔ sem2105 v := by
  change ((v 3 + v 4 + v 19) < (v 8 + v 9 + v 14)) ↔ ((v 3 + v 4 - v 8 - v 9 - v 14 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge359 (v : Vars) : (S v 0 4 4 < S v 1 2 4) ↔ sem2113 v := by
  change ((v 4 + v 4 + v 22) < (v 8 + v 10 + v 15)) ↔ ((2 * v 4 - v 8 - v 10 - v 15 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34352390144
