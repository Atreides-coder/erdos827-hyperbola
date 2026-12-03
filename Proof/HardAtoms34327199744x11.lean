module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1320 (v : Vars) : (S v 2 4 6 < S v 1 4 4) ↔ sem3602 v := by
  change ((v 15 + v 17 + v 24) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 17 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1321 (v : Vars) : (S v 1 5 6 = S v 2 4 5) ↔ sem8484 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 11 + v 12 - v 15 - v 16 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 16 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1322 (v : Vars) : (S v 1 3 6 < S v 2 3 4) ↔ sem2319 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 12 - v 14 - v 15 - v 19 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1323 (v : Vars) : (S v 1 2 6 = S v 4 5 6) ↔ sem8487 v := by
  change ((v 8 + v 12 + v 17) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 12 + v 17 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1324 (v : Vars) : (S v 0 4 5 < S v 0 1 2) ↔ sem3484 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 4 - v 5 + v 8 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1325 (v : Vars) : (S v 1 4 5 < S v 1 1 2) ↔ sem3486 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1326 (v : Vars) : (S v 2 4 5 < S v 1 2 2) ↔ sem3488 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1327 (v : Vars) : (S v 3 4 5 < S v 1 2 3) ↔ sem3482 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1328 (v : Vars) : (S v 4 4 5 < S v 1 2 4) ↔ sem3490 v := by
  change ((v 22 + v 23 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1329 (v : Vars) : (S v 4 5 5 < S v 1 2 5) ↔ sem3492 v := by
  change ((v 23 + v 23 + v 25) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1330 (v : Vars) : ((L v 1 + L v 2) < (L v 4 + L v 5)) ↔ sem3495 v := by
  change ((v 29 + v 30) < (v 32 + v 33)) ↔ ((v 29 + v 30 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1331 (v : Vars) : (S v 1 4 6 = S v 2 5 6) ↔ sem8489 v := by
  change ((v 10 + v 12 + v 24) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 12 - v 16 - v 17 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 16 - v 17 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1332 (v : Vars) : (S v 0 2 5 < S v 0 1 4) ↔ sem3500 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 + v 4 - v 5 + v 10 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1333 (v : Vars) : (S v 1 2 5 < S v 1 1 4) ↔ sem3502 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 - v 8 + 2 * v 10 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1334 (v : Vars) : (S v 2 2 5 < S v 1 2 4) ↔ sem3504 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 - v 13 + v 15 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1335 (v : Vars) : (S v 2 3 5 < S v 1 3 4) ↔ sem3498 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 16 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1336 (v : Vars) : (S v 2 4 5 < S v 1 4 4) ↔ sem3506 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 10 + v 22)) ↔ (0 < (2 * v 10 - v 15 - v 16 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1337 (v : Vars) : (S v 2 5 5 < S v 1 4 5) ↔ sem3508 v := by
  change ((v 16 + v 16 + v 25) < (v 10 + v 11 + v 23)) ↔ (0 < (v 10 + v 11 - 2 * v 16 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1338 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 5)) ↔ sem3511 v := by
  change ((v 29 + v 32) < (v 30 + v 33)) ↔ ((v 29 - v 30 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1339 (v : Vars) : (S v 1 5 6 = S v 2 4 6) ↔ sem8491 v := by
  change ((v 11 + v 12 + v 26) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 11 + v 12 - v 15 - v 17 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 15 - v 17 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1340 (v : Vars) : (S v 0 2 4 < S v 0 1 5) ↔ sem2266 v := by
  change ((v 2 + v 4 + v 15) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 4 + v 5 + v 11 - v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1341 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 4)) ↔ sem2279 v := by
  change ((v 29 + v 33) < (v 30 + v 32)) ↔ ((v 29 - v 30 - v 32 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1342 (v : Vars) : (S v 0 1 5 < S v 0 2 4) ↔ sem2265 v := by
  change ((v 1 + v 5 + v 11) < (v 2 + v 4 + v 15)) ↔ ((v 1 - v 2 - v 4 + v 5 + v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1343 (v : Vars) : (S v 1 1 5 < S v 1 2 4) ↔ sem2267 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 10 + v 15)) ↔ ((v 7 - v 8 - v 10 + 2 * v 11 - v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1344 (v : Vars) : (S v 1 2 5 < S v 2 2 4) ↔ sem2269 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 15 + v 15)) ↔ ((v 8 + v 11 - v 13 - 2 * v 15 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1345 (v : Vars) : (S v 1 3 5 < S v 2 3 4) ↔ sem2271 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 15 + v 19)) ↔ ((v 9 + v 11 - v 14 - v 15 - v 19 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1346 (v : Vars) : (S v 1 4 5 < S v 2 4 4) ↔ sem2273 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 15 + v 22)) ↔ ((v 10 + v 11 - 2 * v 15 - v 22 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1347 (v : Vars) : (S v 1 5 5 < S v 2 4 5) ↔ sem2275 v := by
  change ((v 11 + v 11 + v 25) < (v 15 + v 16 + v 23)) ↔ ((2 * v 11 - v 15 - v 16 - v 23 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1348 (v : Vars) : (S v 1 3 6 = S v 1 4 5) ↔ sem8495 v := by
  change ((v 9 + v 12 + v 21) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 9 - v 10 - v 11 + v 12 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1349 (v : Vars) : (S v 0 4 5 < S v 0 3 6) ↔ sem3466 v := by
  change ((v 4 + v 5 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 - v 4 - v 5 + v 6 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1350 (v : Vars) : (S v 1 3 6 = S v 3 4 5) ↔ sem8497 v := by
  change ((v 9 + v 12 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1351 (v : Vars) : (S v 1 4 6 = S v 3 4 5) ↔ sem8499 v := by
  change ((v 10 + v 12 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 10 + v 12 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1352 (v : Vars) : (S v 1 5 6 = S v 3 4 5) ↔ sem8501 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 11 + v 12 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1353 (v : Vars) : (S v 1 5 6 = S v 3 4 6) ↔ sem8503 v := by
  change ((v 11 + v 12 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 11 + v 12 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1354 (v : Vars) : (S v 0 3 4 < S v 0 1 5) ↔ sem2602 v := by
  change ((v 3 + v 4 + v 19) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 - v 4 + v 5 + v 11 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1355 (v : Vars) : (S v 2 3 6 = S v 2 4 5) ↔ sem8506 v := by
  change ((v 14 + v 17 + v 21) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 14 - v 15 - v 16 + v 17 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 - v 15 - v 16 + v 17 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1356 (v : Vars) : (S v 1 4 5 < S v 1 3 6) ↔ sem3468 v := by
  change ((v 10 + v 11 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 - v 10 - v 11 + v 12 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1357 (v : Vars) : (S v 2 3 6 = S v 3 4 5) ↔ sem8508 v := by
  change ((v 14 + v 17 + v 21) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 14 + v 17 - v 19 - v 20 + v 21 - v 23) < 0) ∧ ¬ (0 < (v 14 + v 17 - v 19 - v 20 + v 21 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1358 (v : Vars) : (S v 2 4 6 = S v 3 4 5) ↔ sem8510 v := by
  change ((v 15 + v 17 + v 24) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 15 + v 17 - v 19 - v 20 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 15 + v 17 - v 19 - v 20 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1359 (v : Vars) : (S v 2 5 6 = S v 3 4 5) ↔ sem8512 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 20 + v 23)) ↔ ¬ ((v 16 + v 17 - v 19 - v 20 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 20 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1360 (v : Vars) : (S v 2 5 6 = S v 3 4 6) ↔ sem8514 v := by
  change ((v 16 + v 17 + v 26) = (v 19 + v 21 + v 24)) ↔ ¬ ((v 16 + v 17 - v 19 - v 21 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 16 + v 17 - v 19 - v 21 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1361 (v : Vars) : (S v 0 3 4 < S v 0 2 5) ↔ sem3146 v := by
  change ((v 3 + v 4 + v 19) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 - v 4 + v 5 + v 16 - v 19))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
