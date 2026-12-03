module

public import Proof.HardSem34327199744
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34327199744
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge1200 (v : Vars) : (S v 2 2 4 < S v 1 2 3) ↔ sem3568 v := by
  change ((v 13 + v 15 + v 15) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 - v 13 + v 14 - 2 * v 15))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1201 (v : Vars) : (S v 2 3 4 < S v 1 3 3) ↔ sem3570 v := by
  change ((v 14 + v 15 + v 19) < (v 9 + v 9 + v 18)) ↔ (0 < (2 * v 9 - v 14 - v 15 + v 18 - v 19))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1202 (v : Vars) : (S v 2 4 4 < S v 1 3 4) ↔ sem3572 v := by
  change ((v 15 + v 15 + v 22) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - 2 * v 15 + v 19 - v 22))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1203 (v : Vars) : (S v 2 4 5 < S v 1 3 5) ↔ sem3562 v := by
  change ((v 15 + v 16 + v 23) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 15 - v 16 + v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1204 (v : Vars) : ((L v 1 + L v 3) < (L v 2 + L v 4)) ↔ sem3575 v := by
  change ((v 29 + v 31) < (v 30 + v 32)) ↔ ((v 29 - v 30 + v 31 - v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1205 (v : Vars) : (S v 1 4 6 = S v 2 3 6) ↔ sem8419 v := by
  change ((v 10 + v 12 + v 24) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 10 + v 12 - v 14 - v 17 - v 21 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 14 - v 17 - v 21 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1206 (v : Vars) : (S v 0 2 3 < S v 0 1 4) ↔ sem2058 v := by
  change ((v 2 + v 3 + v 14) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 - v 2 - v 3 + v 4 + v 10 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1207 (v : Vars) : ((L v 1 + L v 4) < (L v 2 + L v 3)) ↔ sem2071 v := by
  change ((v 29 + v 32) < (v 30 + v 31)) ↔ ((v 29 - v 30 - v 31 + v 32) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1208 (v : Vars) : (S v 0 1 4 < S v 0 2 3) ↔ sem2057 v := by
  change ((v 1 + v 4 + v 10) < (v 2 + v 3 + v 14)) ↔ ((v 1 - v 2 - v 3 + v 4 + v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1209 (v : Vars) : (S v 1 1 4 < S v 1 2 3) ↔ sem2059 v := by
  change ((v 7 + v 10 + v 10) < (v 8 + v 9 + v 14)) ↔ ((v 7 - v 8 - v 9 + 2 * v 10 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1210 (v : Vars) : (S v 1 2 4 < S v 2 2 3) ↔ sem2061 v := by
  change ((v 8 + v 10 + v 15) < (v 13 + v 14 + v 14)) ↔ ((v 8 + v 10 - v 13 - 2 * v 14 + v 15) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1211 (v : Vars) : (S v 1 3 4 < S v 2 3 3) ↔ sem2063 v := by
  change ((v 9 + v 10 + v 19) < (v 14 + v 14 + v 18)) ↔ ((v 9 + v 10 - 2 * v 14 - v 18 + v 19) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1212 (v : Vars) : (S v 1 4 4 < S v 2 3 4) ↔ sem2065 v := by
  change ((v 10 + v 10 + v 22) < (v 14 + v 15 + v 19)) ↔ ((2 * v 10 - v 14 - v 15 - v 19 + v 22) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1213 (v : Vars) : (S v 1 4 5 < S v 2 3 5) ↔ sem2067 v := by
  change ((v 10 + v 11 + v 23) < (v 14 + v 16 + v 20)) ↔ ((v 10 + v 11 - v 14 - v 16 - v 20 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1214 (v : Vars) : (S v 1 2 3 = S v 1 5 6) ↔ sem8423 v := by
  change ((v 8 + v 9 + v 14) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 8 + v 9 - v 11 - v 12 + v 14 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 - v 11 - v 12 + v 14 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1215 (v : Vars) : (S v 0 5 6 < S v 0 2 3) ↔ sem3370 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 3 + v 14)) ↔ (0 < (v 2 + v 3 - v 5 - v 6 + v 14 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1216 (v : Vars) : (S v 1 2 5 = S v 1 3 6) ↔ sem8425 v := by
  change ((v 8 + v 11 + v 16) = (v 9 + v 12 + v 21)) ↔ ¬ ((v 8 - v 9 + v 11 - v 12 + v 16 - v 21) < 0) ∧ ¬ (0 < (v 8 - v 9 + v 11 - v 12 + v 16 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1217 (v : Vars) : (S v 0 3 6 < S v 0 2 5) ↔ sem3386 v := by
  change ((v 3 + v 6 + v 21) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 3 + v 5 - v 6 + v 16 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1218 (v : Vars) : (S v 1 2 6 = S v 1 3 5) ↔ sem8427 v := by
  change ((v 8 + v 12 + v 17) = (v 9 + v 11 + v 20)) ↔ ¬ ((v 8 - v 9 - v 11 + v 12 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 8 - v 9 - v 11 + v 12 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1219 (v : Vars) : (S v 0 3 5 < S v 0 2 6) ↔ sem3402 v := by
  change ((v 3 + v 5 + v 20) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 3 - v 5 + v 6 + v 17 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1220 (v : Vars) : (S v 0 2 6 < S v 0 3 5) ↔ sem3401 v := by
  change ((v 2 + v 6 + v 17) < (v 3 + v 5 + v 20)) ↔ ((v 2 - v 3 - v 5 + v 6 + v 17 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1221 (v : Vars) : (S v 1 2 3 = S v 2 5 6) ↔ sem8430 v := by
  change ((v 8 + v 9 + v 14) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 8 + v 9 + v 14 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1222 (v : Vars) : (S v 0 5 6 < S v 0 1 3) ↔ sem2922 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 - v 5 - v 6 + v 9 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1223 (v : Vars) : (S v 1 5 6 < S v 1 1 3) ↔ sem2924 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 + 2 * v 9 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1224 (v : Vars) : (S v 1 2 5 = S v 2 3 6) ↔ sem8432 v := by
  change ((v 8 + v 11 + v 16) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 8 + v 11 - v 14 + v 16 - v 17 - v 21) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 14 + v 16 - v 17 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1225 (v : Vars) : (S v 0 3 6 < S v 0 1 5) ↔ sem2938 v := by
  change ((v 3 + v 6 + v 21) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 3 + v 5 - v 6 + v 11 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1226 (v : Vars) : (S v 1 3 6 < S v 1 1 5) ↔ sem2940 v := by
  change ((v 9 + v 12 + v 21) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 9 + 2 * v 11 - v 12 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1227 (v : Vars) : (S v 1 2 6 = S v 2 3 5) ↔ sem8434 v := by
  change ((v 8 + v 12 + v 17) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 8 + v 12 - v 14 - v 16 + v 17 - v 20) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 14 - v 16 + v 17 - v 20))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1228 (v : Vars) : (S v 0 3 5 < S v 0 1 6) ↔ sem2954 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 3 - v 5 + v 6 + v 12 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1229 (v : Vars) : (S v 0 1 6 < S v 0 3 5) ↔ sem2953 v := by
  change ((v 1 + v 6 + v 12) < (v 3 + v 5 + v 20)) ↔ ((v 1 - v 3 - v 5 + v 6 + v 12 - v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1230 (v : Vars) : (S v 1 2 3 = S v 3 5 6) ↔ sem8437 v := by
  change ((v 8 + v 9 + v 14) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 9 + v 14 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 9 + v 14 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1231 (v : Vars) : (S v 0 5 6 < S v 0 1 2) ↔ sem2362 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 5 - v 6 + v 8 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1232 (v : Vars) : (S v 1 5 6 < S v 1 1 2) ↔ sem2364 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1233 (v : Vars) : (S v 2 5 6 < S v 1 2 2) ↔ sem2366 v := by
  change ((v 16 + v 17 + v 26) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1234 (v : Vars) : (S v 1 2 4 < S v 4 5 6) ↔ sem2369 v := by
  change ((v 8 + v 10 + v 15) < (v 23 + v 24 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1235 (v : Vars) : (S v 1 2 5 < S v 5 5 6) ↔ sem2371 v := by
  change ((v 8 + v 11 + v 16) < (v 25 + v 26 + v 26)) ↔ ((v 8 + v 11 + v 16 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1236 (v : Vars) : (S v 1 2 6 < S v 5 6 6) ↔ sem2373 v := by
  change ((v 8 + v 12 + v 17) < (v 26 + v 26 + v 27)) ↔ ((v 8 + v 12 + v 17 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1237 (v : Vars) : ((L v 1 + L v 2) < (L v 5 + L v 6)) ↔ sem2375 v := by
  change ((v 29 + v 30) < (v 33 + v 34)) ↔ ((v 29 + v 30 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1238 (v : Vars) : (S v 1 3 5 = S v 2 3 6) ↔ sem8439 v := by
  change ((v 9 + v 11 + v 20) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 9 + v 11 - v 14 - v 17 + v 20 - v 21) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 14 - v 17 + v 20 - v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1239 (v : Vars) : (S v 0 2 6 < S v 0 1 5) ↔ sem2378 v := by
  change ((v 2 + v 6 + v 17) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 + v 5 - v 6 + v 11 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1240 (v : Vars) : (S v 1 2 6 < S v 1 1 5) ↔ sem2380 v := by
  change ((v 8 + v 12 + v 17) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 8 + 2 * v 11 - v 12 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1241 (v : Vars) : (S v 2 2 6 < S v 1 2 5) ↔ sem2382 v := by
  change ((v 13 + v 17 + v 17) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 - v 13 + v 16 - 2 * v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1242 (v : Vars) : (S v 1 4 5 < S v 2 4 6) ↔ sem2385 v := by
  change ((v 10 + v 11 + v 23) < (v 15 + v 17 + v 24)) ↔ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1243 (v : Vars) : (S v 1 5 5 < S v 2 5 6) ↔ sem2387 v := by
  change ((v 11 + v 11 + v 25) < (v 16 + v 17 + v 26)) ↔ ((2 * v 11 - v 16 - v 17 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1244 (v : Vars) : (S v 1 5 6 < S v 2 6 6) ↔ sem2389 v := by
  change ((v 11 + v 12 + v 26) < (v 17 + v 17 + v 27)) ↔ ((v 11 + v 12 - 2 * v 17 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1245 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 6)) ↔ sem2391 v := by
  change ((v 29 + v 33) < (v 30 + v 34)) ↔ ((v 29 - v 30 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1246 (v : Vars) : (S v 1 3 6 = S v 2 3 5) ↔ sem8441 v := by
  change ((v 9 + v 12 + v 21) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1247 (v : Vars) : (S v 0 2 5 < S v 0 1 6) ↔ sem2394 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 2 - v 5 + v 6 + v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1248 (v : Vars) : (S v 1 2 5 < S v 1 1 6) ↔ sem2396 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 8 - v 11 + 2 * v 12 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1249 (v : Vars) : (S v 2 2 5 < S v 1 2 6) ↔ sem2398 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 13 - 2 * v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1250 (v : Vars) : (S v 1 4 6 < S v 2 4 5) ↔ sem2401 v := by
  change ((v 10 + v 12 + v 24) < (v 15 + v 16 + v 23)) ↔ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1251 (v : Vars) : (S v 1 5 6 < S v 2 5 5) ↔ sem2403 v := by
  change ((v 11 + v 12 + v 26) < (v 16 + v 16 + v 25)) ↔ ((v 11 + v 12 - 2 * v 16 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1252 (v : Vars) : (S v 1 6 6 < S v 2 5 6) ↔ sem2405 v := by
  change ((v 12 + v 12 + v 27) < (v 16 + v 17 + v 26)) ↔ ((2 * v 12 - v 16 - v 17 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1253 (v : Vars) : ((L v 1 + L v 6) < (L v 2 + L v 5)) ↔ sem2407 v := by
  change ((v 29 + v 34) < (v 30 + v 33)) ↔ ((v 29 - v 30 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1254 (v : Vars) : (S v 0 1 6 < S v 0 2 5) ↔ sem2393 v := by
  change ((v 1 + v 6 + v 12) < (v 2 + v 5 + v 16)) ↔ ((v 1 - v 2 - v 5 + v 6 + v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1255 (v : Vars) : (S v 1 1 6 < S v 1 2 5) ↔ sem2395 v := by
  change ((v 7 + v 12 + v 12) < (v 8 + v 11 + v 16)) ↔ ((v 7 - v 8 - v 11 + 2 * v 12 - v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1256 (v : Vars) : (S v 1 2 6 < S v 2 2 5) ↔ sem2397 v := by
  change ((v 8 + v 12 + v 17) < (v 13 + v 16 + v 16)) ↔ ((v 8 + v 12 - v 13 - 2 * v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1257 (v : Vars) : (S v 2 4 5 < S v 1 4 6) ↔ sem2402 v := by
  change ((v 15 + v 16 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1258 (v : Vars) : (S v 2 5 5 < S v 1 5 6) ↔ sem2404 v := by
  change ((v 16 + v 16 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 16 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1259 (v : Vars) : (S v 2 5 6 < S v 1 6 6) ↔ sem2406 v := by
  change ((v 16 + v 17 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 16 - v 17 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1260 (v : Vars) : ((L v 2 + L v 5) < (L v 1 + L v 6)) ↔ sem2408 v := by
  change ((v 30 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 30 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1261 (v : Vars) : (S v 1 2 5 = S v 3 5 6) ↔ sem8444 v := by
  change ((v 8 + v 11 + v 16) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 11 + v 16 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1262 (v : Vars) : (S v 3 4 6 < S v 1 2 4) ↔ sem3610 v := by
  change ((v 19 + v 21 + v 24) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1263 (v : Vars) : (S v 1 3 5 = S v 2 5 6) ↔ sem8446 v := by
  change ((v 9 + v 11 + v 20) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 9 + v 11 - v 16 - v 17 + v 20 - v 26) < 0) ∧ ¬ (0 < (v 9 + v 11 - v 16 - v 17 + v 20 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1264 (v : Vars) : (S v 2 4 6 < S v 1 3 4) ↔ sem3626 v := by
  change ((v 15 + v 17 + v 24) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 15 - v 17 + v 19 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1265 (v : Vars) : (S v 1 5 6 = S v 2 3 5) ↔ sem8448 v := by
  change ((v 11 + v 12 + v 26) = (v 14 + v 16 + v 20)) ↔ ¬ ((v 11 + v 12 - v 14 - v 16 - v 20 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 14 - v 16 - v 20 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1266 (v : Vars) : (S v 1 4 6 < S v 2 3 4) ↔ sem2209 v := by
  change ((v 10 + v 12 + v 24) < (v 14 + v 15 + v 19)) ↔ ((v 10 + v 12 - v 14 - v 15 - v 19 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1267 (v : Vars) : (S v 1 2 6 = S v 3 5 6) ↔ sem8451 v := by
  change ((v 8 + v 12 + v 17) = (v 20 + v 21 + v 26)) ↔ ¬ ((v 8 + v 12 + v 17 - v 20 - v 21 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 12 + v 17 - v 20 - v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1268 (v : Vars) : (S v 0 3 5 < S v 0 1 2) ↔ sem3516 v := by
  change ((v 3 + v 5 + v 20) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 - v 3 - v 5 + v 8 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1269 (v : Vars) : (S v 1 3 5 < S v 1 1 2) ↔ sem3518 v := by
  change ((v 9 + v 11 + v 20) < (v 7 + v 8 + v 8)) ↔ (0 < (v 7 + 2 * v 8 - v 9 - v 11 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1270 (v : Vars) : (S v 2 3 5 < S v 1 2 2) ↔ sem3520 v := by
  change ((v 14 + v 16 + v 20) < (v 8 + v 8 + v 13)) ↔ (0 < (2 * v 8 + v 13 - v 14 - v 16 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1271 (v : Vars) : (S v 3 3 5 < S v 1 2 3) ↔ sem3522 v := by
  change ((v 18 + v 20 + v 20) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 18 - 2 * v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1272 (v : Vars) : (S v 3 4 5 < S v 1 2 4) ↔ sem3514 v := by
  change ((v 19 + v 20 + v 23) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1273 (v : Vars) : (S v 3 5 5 < S v 1 2 5) ↔ sem3524 v := by
  change ((v 20 + v 20 + v 25) < (v 8 + v 11 + v 16)) ↔ (0 < (v 8 + v 11 + v 16 - 2 * v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1274 (v : Vars) : ((L v 1 + L v 2) < (L v 3 + L v 5)) ↔ sem3527 v := by
  change ((v 29 + v 30) < (v 31 + v 33)) ↔ ((v 29 + v 30 - v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1275 (v : Vars) : (S v 1 3 6 = S v 2 5 6) ↔ sem8453 v := by
  change ((v 9 + v 12 + v 21) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 9 + v 12 - v 16 - v 17 + v 21 - v 26) < 0) ∧ ¬ (0 < (v 9 + v 12 - v 16 - v 17 + v 21 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1276 (v : Vars) : (S v 0 2 5 < S v 0 1 3) ↔ sem3532 v := by
  change ((v 2 + v 5 + v 16) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 - v 2 + v 3 - v 5 + v 9 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1277 (v : Vars) : (S v 1 2 5 < S v 1 1 3) ↔ sem3534 v := by
  change ((v 8 + v 11 + v 16) < (v 7 + v 9 + v 9)) ↔ (0 < (v 7 - v 8 + 2 * v 9 - v 11 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1278 (v : Vars) : (S v 2 2 5 < S v 1 2 3) ↔ sem3536 v := by
  change ((v 13 + v 16 + v 16) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 - v 13 + v 14 - 2 * v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1279 (v : Vars) : (S v 2 3 5 < S v 1 3 3) ↔ sem3538 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 9 + v 18)) ↔ (0 < (2 * v 9 - v 14 - v 16 + v 18 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1280 (v : Vars) : (S v 2 4 5 < S v 1 3 4) ↔ sem3530 v := by
  change ((v 15 + v 16 + v 23) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 15 - v 16 + v 19 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1281 (v : Vars) : (S v 2 5 5 < S v 1 3 5) ↔ sem3540 v := by
  change ((v 16 + v 16 + v 25) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - 2 * v 16 + v 20 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1282 (v : Vars) : ((L v 1 + L v 3) < (L v 2 + L v 5)) ↔ sem3543 v := by
  change ((v 29 + v 31) < (v 30 + v 33)) ↔ ((v 29 - v 30 + v 31 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1283 (v : Vars) : (S v 1 5 6 = S v 2 3 6) ↔ sem8455 v := by
  change ((v 11 + v 12 + v 26) = (v 14 + v 17 + v 21)) ↔ ¬ ((v 11 + v 12 - v 14 - v 17 - v 21 + v 26) < 0) ∧ ¬ (0 < (v 11 + v 12 - v 14 - v 17 - v 21 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1284 (v : Vars) : (S v 0 2 3 < S v 0 1 5) ↔ sem2138 v := by
  change ((v 2 + v 3 + v 14) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 2 - v 3 + v 5 + v 11 - v 14))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1285 (v : Vars) : ((L v 1 + L v 5) < (L v 2 + L v 3)) ↔ sem2151 v := by
  change ((v 29 + v 33) < (v 30 + v 31)) ↔ ((v 29 - v 30 - v 31 + v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1286 (v : Vars) : (S v 0 1 5 < S v 0 2 3) ↔ sem2137 v := by
  change ((v 1 + v 5 + v 11) < (v 2 + v 3 + v 14)) ↔ ((v 1 - v 2 - v 3 + v 5 + v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1287 (v : Vars) : (S v 1 1 5 < S v 1 2 3) ↔ sem2139 v := by
  change ((v 7 + v 11 + v 11) < (v 8 + v 9 + v 14)) ↔ ((v 7 - v 8 - v 9 + 2 * v 11 - v 14) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1288 (v : Vars) : (S v 1 2 5 < S v 2 2 3) ↔ sem2141 v := by
  change ((v 8 + v 11 + v 16) < (v 13 + v 14 + v 14)) ↔ ((v 8 + v 11 - v 13 - 2 * v 14 + v 16) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1289 (v : Vars) : (S v 1 3 5 < S v 2 3 3) ↔ sem2143 v := by
  change ((v 9 + v 11 + v 20) < (v 14 + v 14 + v 18)) ↔ ((v 9 + v 11 - 2 * v 14 - v 18 + v 20) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1290 (v : Vars) : (S v 1 4 5 < S v 2 3 4) ↔ sem2145 v := by
  change ((v 10 + v 11 + v 23) < (v 14 + v 15 + v 19)) ↔ ((v 10 + v 11 - v 14 - v 15 - v 19 + v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1291 (v : Vars) : (S v 1 5 5 < S v 2 3 5) ↔ sem2147 v := by
  change ((v 11 + v 11 + v 25) < (v 14 + v 16 + v 20)) ↔ ((2 * v 11 - v 14 - v 16 - v 20 + v 25) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1292 (v : Vars) : (S v 1 2 4 = S v 1 5 6) ↔ sem8459 v := by
  change ((v 8 + v 10 + v 15) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 8 + v 10 - v 11 - v 12 + v 15 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 - v 11 - v 12 + v 15 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1293 (v : Vars) : (S v 0 5 6 < S v 0 2 4) ↔ sem3418 v := by
  change ((v 5 + v 6 + v 26) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 5 - v 6 + v 15 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1294 (v : Vars) : (S v 1 2 5 = S v 1 4 6) ↔ sem8461 v := by
  change ((v 8 + v 11 + v 16) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 8 - v 10 + v 11 - v 12 + v 16 - v 24) < 0) ∧ ¬ (0 < (v 8 - v 10 + v 11 - v 12 + v 16 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1295 (v : Vars) : (S v 0 4 6 < S v 0 2 5) ↔ sem3434 v := by
  change ((v 4 + v 6 + v 24) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 - v 4 + v 5 - v 6 + v 16 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1296 (v : Vars) : (S v 1 2 6 = S v 1 4 5) ↔ sem8463 v := by
  change ((v 8 + v 12 + v 17) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 8 - v 10 - v 11 + v 12 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 - v 10 - v 11 + v 12 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1297 (v : Vars) : (S v 0 4 5 < S v 0 2 6) ↔ sem3450 v := by
  change ((v 4 + v 5 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 - v 4 - v 5 + v 6 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1298 (v : Vars) : (S v 0 2 6 < S v 0 4 5) ↔ sem3449 v := by
  change ((v 2 + v 6 + v 17) < (v 4 + v 5 + v 23)) ↔ ((v 2 - v 4 - v 5 + v 6 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1299 (v : Vars) : (S v 1 2 4 = S v 2 5 6) ↔ sem8466 v := by
  change ((v 8 + v 10 + v 15) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 16 - v 17 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1300 (v : Vars) : (S v 0 5 6 < S v 0 1 4) ↔ sem3018 v := by
  change ((v 5 + v 6 + v 26) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 5 - v 6 + v 10 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1301 (v : Vars) : (S v 1 5 6 < S v 1 1 4) ↔ sem3020 v := by
  change ((v 11 + v 12 + v 26) < (v 7 + v 10 + v 10)) ↔ (0 < (v 7 + 2 * v 10 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1302 (v : Vars) : (S v 1 2 5 = S v 2 4 6) ↔ sem8468 v := by
  change ((v 8 + v 11 + v 16) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0) ∧ ¬ (0 < (v 8 + v 11 - v 15 + v 16 - v 17 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1303 (v : Vars) : (S v 0 4 6 < S v 0 1 5) ↔ sem3034 v := by
  change ((v 4 + v 6 + v 24) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1304 (v : Vars) : (S v 1 4 6 < S v 1 1 5) ↔ sem3036 v := by
  change ((v 10 + v 12 + v 24) < (v 7 + v 11 + v 11)) ↔ (0 < (v 7 - v 10 + 2 * v 11 - v 12 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1305 (v : Vars) : (S v 1 2 6 = S v 2 4 5) ↔ sem8470 v := by
  change ((v 8 + v 12 + v 17) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0) ∧ ¬ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1306 (v : Vars) : (S v 0 4 5 < S v 0 1 6) ↔ sem3050 v := by
  change ((v 4 + v 5 + v 23) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1307 (v : Vars) : (S v 0 1 6 < S v 0 4 5) ↔ sem3049 v := by
  change ((v 1 + v 6 + v 12) < (v 4 + v 5 + v 23)) ↔ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1308 (v : Vars) : (S v 1 2 4 = S v 4 5 6) ↔ sem8473 v := by
  change ((v 8 + v 10 + v 15) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 10 + v 15 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 10 + v 15 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1309 (v : Vars) : (S v 3 5 6 < S v 1 2 3) ↔ sem2368 v := by
  change ((v 20 + v 21 + v 26) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1310 (v : Vars) : (S v 1 4 5 = S v 2 4 6) ↔ sem8475 v := by
  change ((v 10 + v 11 + v 23) = (v 15 + v 17 + v 24)) ↔ ¬ ((v 10 + v 11 - v 15 - v 17 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 15 - v 17 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1311 (v : Vars) : (S v 2 3 6 < S v 1 3 5) ↔ sem2384 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 11 + v 20)) ↔ (0 < (v 9 + v 11 - v 14 - v 17 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1312 (v : Vars) : (S v 1 4 6 = S v 2 4 5) ↔ sem8477 v := by
  change ((v 10 + v 12 + v 24) = (v 15 + v 16 + v 23)) ↔ ¬ ((v 10 + v 12 - v 15 - v 16 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 10 + v 12 - v 15 - v 16 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1313 (v : Vars) : (S v 2 3 5 < S v 1 3 6) ↔ sem2400 v := by
  change ((v 14 + v 16 + v 20) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 14 - v 16 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1314 (v : Vars) : (S v 1 3 6 < S v 2 3 5) ↔ sem2399 v := by
  change ((v 9 + v 12 + v 21) < (v 14 + v 16 + v 20)) ↔ ((v 9 + v 12 - v 14 - v 16 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1315 (v : Vars) : (S v 1 2 5 = S v 4 5 6) ↔ sem8480 v := by
  change ((v 8 + v 11 + v 16) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 8 + v 11 + v 16 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 8 + v 11 + v 16 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1316 (v : Vars) : (S v 3 4 6 < S v 1 2 3) ↔ sem3578 v := by
  change ((v 19 + v 21 + v 24) < (v 8 + v 9 + v 14)) ↔ (0 < (v 8 + v 9 + v 14 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1317 (v : Vars) : (S v 4 4 6 < S v 1 2 4) ↔ sem3586 v := by
  change ((v 22 + v 24 + v 24) < (v 8 + v 10 + v 15)) ↔ (0 < (v 8 + v 10 + v 15 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge1318 (v : Vars) : (S v 1 4 5 = S v 2 5 6) ↔ sem8482 v := by
  change ((v 10 + v 11 + v 23) = (v 16 + v 17 + v 26)) ↔ ¬ ((v 10 + v 11 - v 16 - v 17 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 10 + v 11 - v 16 - v 17 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge1319 (v : Vars) : (S v 2 3 6 < S v 1 3 4) ↔ sem3594 v := by
  change ((v 14 + v 17 + v 21) < (v 9 + v 10 + v 19)) ↔ (0 < (v 9 + v 10 - v 14 - v 17 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
end E827Hard.M34327199744
