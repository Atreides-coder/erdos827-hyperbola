module

public import Proof.HardSem34343976960
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace E827Hard.M34343976960
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem atomBridge240 (v : Vars) : (S v 1 1 4 < S v 1 5 6) ↔ sem3115 v := by
  change ((v 7 + v 10 + v 10) < (v 11 + v 12 + v 26)) ↔ ((v 7 + 2 * v 10 - v 11 - v 12 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge241 (v : Vars) : (S v 1 2 4 < S v 2 5 6) ↔ sem3117 v := by
  change ((v 8 + v 10 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 8 + v 10 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge242 (v : Vars) : (S v 1 3 4 < S v 3 5 6) ↔ sem3119 v := by
  change ((v 9 + v 10 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 9 + v 10 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge243 (v : Vars) : (S v 1 4 4 < S v 4 5 6) ↔ sem3121 v := by
  change ((v 10 + v 10 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 10 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge244 (v : Vars) : (S v 1 4 5 < S v 5 5 6) ↔ sem3123 v := by
  change ((v 10 + v 11 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 10 + v 11 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge245 (v : Vars) : (S v 1 4 6 < S v 5 6 6) ↔ sem3125 v := by
  change ((v 10 + v 12 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 10 + v 12 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge246 (v : Vars) : ((L v 1 + L v 4) < (L v 5 + L v 6)) ↔ sem3127 v := by
  change ((v 29 + v 32) < (v 33 + v 34)) ↔ ((v 29 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge247 (v : Vars) : (S v 0 1 5 = S v 0 4 6) ↔ sem8219 v := by
  change ((v 1 + v 5 + v 11) = (v 4 + v 6 + v 24)) ↔ ¬ ((v 1 - v 4 + v 5 - v 6 + v 11 - v 24) < 0) ∧ ¬ (0 < (v 1 - v 4 + v 5 - v 6 + v 11 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge248 (v : Vars) : (S v 1 1 5 < S v 1 4 6) ↔ sem3131 v := by
  change ((v 7 + v 11 + v 11) < (v 10 + v 12 + v 24)) ↔ ((v 7 - v 10 + 2 * v 11 - v 12 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge249 (v : Vars) : (S v 1 2 5 < S v 2 4 6) ↔ sem3133 v := by
  change ((v 8 + v 11 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 8 + v 11 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge250 (v : Vars) : (S v 1 3 5 < S v 3 4 6) ↔ sem3135 v := by
  change ((v 9 + v 11 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 9 + v 11 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge251 (v : Vars) : (S v 1 4 5 < S v 4 4 6) ↔ sem3137 v := by
  change ((v 10 + v 11 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 10 + v 11 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge252 (v : Vars) : (S v 1 5 5 < S v 4 5 6) ↔ sem3139 v := by
  change ((v 11 + v 11 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 11 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge253 (v : Vars) : (S v 1 5 6 < S v 4 6 6) ↔ sem3141 v := by
  change ((v 11 + v 12 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 11 + v 12 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge254 (v : Vars) : ((L v 1 + L v 5) < (L v 4 + L v 6)) ↔ sem3143 v := by
  change ((v 29 + v 33) < (v 32 + v 34)) ↔ ((v 29 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge255 (v : Vars) : (S v 0 1 6 = S v 0 4 5) ↔ sem8221 v := by
  change ((v 1 + v 6 + v 12) = (v 4 + v 5 + v 23)) ↔ ¬ ((v 1 - v 4 - v 5 + v 6 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 - v 4 - v 5 + v 6 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge256 (v : Vars) : (S v 1 1 6 < S v 1 4 5) ↔ sem3147 v := by
  change ((v 7 + v 12 + v 12) < (v 10 + v 11 + v 23)) ↔ ((v 7 - v 10 - v 11 + 2 * v 12 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge257 (v : Vars) : (S v 1 2 6 < S v 2 4 5) ↔ sem3149 v := by
  change ((v 8 + v 12 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 8 + v 12 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge258 (v : Vars) : (S v 1 3 6 < S v 3 4 5) ↔ sem3151 v := by
  change ((v 9 + v 12 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 9 + v 12 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge259 (v : Vars) : (S v 1 4 6 < S v 4 4 5) ↔ sem3153 v := by
  change ((v 10 + v 12 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 10 + v 12 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge260 (v : Vars) : (S v 1 5 6 < S v 4 5 5) ↔ sem3155 v := by
  change ((v 11 + v 12 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 11 + v 12 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge261 (v : Vars) : (S v 1 6 6 < S v 4 5 6) ↔ sem3157 v := by
  change ((v 12 + v 12 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 12 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge262 (v : Vars) : ((L v 1 + L v 6) < (L v 4 + L v 5)) ↔ sem3159 v := by
  change ((v 29 + v 34) < (v 32 + v 33)) ↔ ((v 29 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge263 (v : Vars) : (S v 1 4 5 < S v 1 1 6) ↔ sem3148 v := by
  change ((v 10 + v 11 + v 23) < (v 7 + v 12 + v 12)) ↔ (0 < (v 7 - v 10 - v 11 + 2 * v 12 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge264 (v : Vars) : (S v 2 4 5 < S v 1 2 6) ↔ sem3150 v := by
  change ((v 15 + v 16 + v 23) < (v 8 + v 12 + v 17)) ↔ (0 < (v 8 + v 12 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge265 (v : Vars) : (S v 3 4 5 < S v 1 3 6) ↔ sem3152 v := by
  change ((v 19 + v 20 + v 23) < (v 9 + v 12 + v 21)) ↔ (0 < (v 9 + v 12 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge266 (v : Vars) : (S v 4 4 5 < S v 1 4 6) ↔ sem3154 v := by
  change ((v 22 + v 23 + v 23) < (v 10 + v 12 + v 24)) ↔ (0 < (v 10 + v 12 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge267 (v : Vars) : (S v 4 5 5 < S v 1 5 6) ↔ sem3156 v := by
  change ((v 23 + v 23 + v 25) < (v 11 + v 12 + v 26)) ↔ (0 < (v 11 + v 12 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge268 (v : Vars) : (S v 4 5 6 < S v 1 6 6) ↔ sem3158 v := by
  change ((v 23 + v 24 + v 26) < (v 12 + v 12 + v 27)) ↔ (0 < (2 * v 12 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge269 (v : Vars) : ((L v 4 + L v 5) < (L v 1 + L v 6)) ↔ sem3160 v := by
  change ((v 32 + v 33) < (v 29 + v 34)) ↔ (0 < (v 29 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge270 (v : Vars) : (S v 0 1 4 = S v 1 5 6) ↔ sem8224 v := by
  change ((v 1 + v 4 + v 10) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 11 - v 12 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 11 - v 12 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge271 (v : Vars) : (S v 0 5 6 < S v 0 0 4) ↔ sem3164 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 + 2 * v 4 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge272 (v : Vars) : (S v 0 2 4 < S v 2 5 6) ↔ sem3165 v := by
  change ((v 2 + v 4 + v 15) < (v 16 + v 17 + v 26)) ↔ ((v 2 + v 4 + v 15 - v 16 - v 17 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge273 (v : Vars) : (S v 0 3 4 < S v 3 5 6) ↔ sem3167 v := by
  change ((v 3 + v 4 + v 19) < (v 20 + v 21 + v 26)) ↔ ((v 3 + v 4 + v 19 - v 20 - v 21 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge274 (v : Vars) : (S v 0 4 4 < S v 4 5 6) ↔ sem3169 v := by
  change ((v 4 + v 4 + v 22) < (v 23 + v 24 + v 26)) ↔ ((2 * v 4 + v 22 - v 23 - v 24 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge275 (v : Vars) : (S v 0 4 5 < S v 5 5 6) ↔ sem3171 v := by
  change ((v 4 + v 5 + v 23) < (v 25 + v 26 + v 26)) ↔ ((v 4 + v 5 + v 23 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge276 (v : Vars) : (S v 0 4 6 < S v 5 6 6) ↔ sem3173 v := by
  change ((v 4 + v 6 + v 24) < (v 26 + v 26 + v 27)) ↔ ((v 4 + v 6 + v 24 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge277 (v : Vars) : ((L v 0 + L v 4) < (L v 5 + L v 6)) ↔ sem3175 v := by
  change ((v 28 + v 32) < (v 33 + v 34)) ↔ ((v 28 + v 32 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge278 (v : Vars) : (S v 0 1 5 = S v 1 4 6) ↔ sem8226 v := by
  change ((v 1 + v 5 + v 11) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 1 + v 5 - v 10 + v 11 - v 12 - v 24) < 0) ∧ ¬ (0 < (v 1 + v 5 - v 10 + v 11 - v 12 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge279 (v : Vars) : (S v 0 4 6 < S v 0 0 5) ↔ sem3180 v := by
  change ((v 4 + v 6 + v 24) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 4 + 2 * v 5 - v 6 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge280 (v : Vars) : (S v 0 2 5 < S v 2 4 6) ↔ sem3181 v := by
  change ((v 2 + v 5 + v 16) < (v 15 + v 17 + v 24)) ↔ ((v 2 + v 5 - v 15 + v 16 - v 17 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge281 (v : Vars) : (S v 0 3 5 < S v 3 4 6) ↔ sem3183 v := by
  change ((v 3 + v 5 + v 20) < (v 19 + v 21 + v 24)) ↔ ((v 3 + v 5 - v 19 + v 20 - v 21 - v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge282 (v : Vars) : (S v 0 4 5 < S v 4 4 6) ↔ sem3185 v := by
  change ((v 4 + v 5 + v 23) < (v 22 + v 24 + v 24)) ↔ ((v 4 + v 5 - v 22 + v 23 - 2 * v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge283 (v : Vars) : (S v 0 5 5 < S v 4 5 6) ↔ sem3187 v := by
  change ((v 5 + v 5 + v 25) < (v 23 + v 24 + v 26)) ↔ ((2 * v 5 - v 23 - v 24 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge284 (v : Vars) : (S v 0 5 6 < S v 4 6 6) ↔ sem3189 v := by
  change ((v 5 + v 6 + v 26) < (v 24 + v 24 + v 27)) ↔ ((v 5 + v 6 - 2 * v 24 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge285 (v : Vars) : ((L v 0 + L v 5) < (L v 4 + L v 6)) ↔ sem3191 v := by
  change ((v 28 + v 33) < (v 32 + v 34)) ↔ ((v 28 - v 32 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge286 (v : Vars) : (S v 0 1 6 = S v 1 4 5) ↔ sem8228 v := by
  change ((v 1 + v 6 + v 12) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 1 + v 6 - v 10 - v 11 + v 12 - v 23) < 0) ∧ ¬ (0 < (v 1 + v 6 - v 10 - v 11 + v 12 - v 23))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge287 (v : Vars) : (S v 0 4 5 < S v 0 0 6) ↔ sem3196 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 4 - v 5 + 2 * v 6 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge288 (v : Vars) : (S v 0 2 6 < S v 2 4 5) ↔ sem3197 v := by
  change ((v 2 + v 6 + v 17) < (v 15 + v 16 + v 23)) ↔ ((v 2 + v 6 - v 15 - v 16 + v 17 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge289 (v : Vars) : (S v 0 3 6 < S v 3 4 5) ↔ sem3199 v := by
  change ((v 3 + v 6 + v 21) < (v 19 + v 20 + v 23)) ↔ ((v 3 + v 6 - v 19 - v 20 + v 21 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge290 (v : Vars) : (S v 0 4 6 < S v 4 4 5) ↔ sem3201 v := by
  change ((v 4 + v 6 + v 24) < (v 22 + v 23 + v 23)) ↔ ((v 4 + v 6 - v 22 - 2 * v 23 + v 24) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge291 (v : Vars) : (S v 0 5 6 < S v 4 5 5) ↔ sem3203 v := by
  change ((v 5 + v 6 + v 26) < (v 23 + v 23 + v 25)) ↔ ((v 5 + v 6 - 2 * v 23 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge292 (v : Vars) : (S v 0 6 6 < S v 4 5 6) ↔ sem3205 v := by
  change ((v 6 + v 6 + v 27) < (v 23 + v 24 + v 26)) ↔ ((2 * v 6 - v 23 - v 24 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge293 (v : Vars) : ((L v 0 + L v 6) < (L v 4 + L v 5)) ↔ sem3207 v := by
  change ((v 28 + v 34) < (v 32 + v 33)) ↔ ((v 28 - v 32 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge294 (v : Vars) : (S v 0 0 6 < S v 0 4 5) ↔ sem3195 v := by
  change ((v 0 + v 6 + v 6) < (v 4 + v 5 + v 23)) ↔ ((v 0 - v 4 - v 5 + 2 * v 6 - v 23) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge295 (v : Vars) : (S v 2 4 5 < S v 0 2 6) ↔ sem3198 v := by
  change ((v 15 + v 16 + v 23) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 15 - v 16 + v 17 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge296 (v : Vars) : (S v 3 4 5 < S v 0 3 6) ↔ sem3200 v := by
  change ((v 19 + v 20 + v 23) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 19 - v 20 + v 21 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge297 (v : Vars) : (S v 4 4 5 < S v 0 4 6) ↔ sem3202 v := by
  change ((v 22 + v 23 + v 23) < (v 4 + v 6 + v 24)) ↔ (0 < (v 4 + v 6 - v 22 - 2 * v 23 + v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge298 (v : Vars) : (S v 4 5 5 < S v 0 5 6) ↔ sem3204 v := by
  change ((v 23 + v 23 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 23 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge299 (v : Vars) : (S v 4 5 6 < S v 0 6 6) ↔ sem3206 v := by
  change ((v 23 + v 24 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 23 - v 24 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge300 (v : Vars) : ((L v 4 + L v 5) < (L v 0 + L v 6)) ↔ sem3208 v := by
  change ((v 32 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 32 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge301 (v : Vars) : (S v 0 1 4 = S v 4 5 6) ↔ sem8231 v := by
  change ((v 1 + v 4 + v 10) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 4 + v 10 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 4 + v 10 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge302 (v : Vars) : (S v 0 5 6 < S v 0 0 1) ↔ sem2620 v := by
  change ((v 5 + v 6 + v 26) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 5 - v 6 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge303 (v : Vars) : (S v 1 5 6 < S v 0 1 1) ↔ sem2622 v := by
  change ((v 11 + v 12 + v 26) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 11 - v 12 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge304 (v : Vars) : (S v 2 5 6 < S v 0 1 2) ↔ sem2618 v := by
  change ((v 16 + v 17 + v 26) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 16 - v 17 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge305 (v : Vars) : (S v 3 5 6 < S v 0 1 3) ↔ sem2624 v := by
  change ((v 20 + v 21 + v 26) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 20 - v 21 - v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge306 (v : Vars) : (S v 0 1 5 < S v 5 5 6) ↔ sem2627 v := by
  change ((v 1 + v 5 + v 11) < (v 25 + v 26 + v 26)) ↔ ((v 1 + v 5 + v 11 - v 25 - 2 * v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge307 (v : Vars) : (S v 0 1 6 < S v 5 6 6) ↔ sem2629 v := by
  change ((v 1 + v 6 + v 12) < (v 26 + v 26 + v 27)) ↔ ((v 1 + v 6 + v 12 - 2 * v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge308 (v : Vars) : ((L v 0 + L v 1) < (L v 5 + L v 6)) ↔ sem2631 v := by
  change ((v 28 + v 29) < (v 33 + v 34)) ↔ ((v 28 + v 29 - v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge309 (v : Vars) : (S v 0 4 5 = S v 1 4 6) ↔ sem8233 v := by
  change ((v 4 + v 5 + v 23) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 4 + v 5 - v 10 - v 12 + v 23 - v 24) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 10 - v 12 + v 23 - v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge310 (v : Vars) : (S v 0 1 6 < S v 0 0 5) ↔ sem2636 v := by
  change ((v 1 + v 6 + v 12) < (v 0 + v 5 + v 5)) ↔ (0 < (v 0 - v 1 + 2 * v 5 - v 6 - v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge311 (v : Vars) : (S v 1 1 6 < S v 0 1 5) ↔ sem2638 v := by
  change ((v 7 + v 12 + v 12) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 - v 7 + v 11 - 2 * v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge312 (v : Vars) : (S v 1 2 6 < S v 0 2 5) ↔ sem2634 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 5 + v 16)) ↔ (0 < (v 2 + v 5 - v 8 - v 12 + v 16 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge313 (v : Vars) : (S v 1 3 6 < S v 0 3 5) ↔ sem2640 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 5 + v 20)) ↔ (0 < (v 3 + v 5 - v 9 - v 12 + v 20 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge314 (v : Vars) : (S v 0 5 5 < S v 1 5 6) ↔ sem2643 v := by
  change ((v 5 + v 5 + v 25) < (v 11 + v 12 + v 26)) ↔ ((2 * v 5 - v 11 - v 12 + v 25 - v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge315 (v : Vars) : (S v 0 5 6 < S v 1 6 6) ↔ sem2645 v := by
  change ((v 5 + v 6 + v 26) < (v 12 + v 12 + v 27)) ↔ ((v 5 + v 6 - 2 * v 12 + v 26 - v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge316 (v : Vars) : ((L v 0 + L v 5) < (L v 1 + L v 6)) ↔ sem2647 v := by
  change ((v 28 + v 33) < (v 29 + v 34)) ↔ ((v 28 - v 29 + v 33 - v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge317 (v : Vars) : (S v 0 4 6 = S v 1 4 5) ↔ sem8235 v := by
  change ((v 4 + v 6 + v 24) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 4 + v 6 - v 10 - v 11 - v 23 + v 24) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 10 - v 11 - v 23 + v 24))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge318 (v : Vars) : (S v 0 1 5 < S v 0 0 6) ↔ sem2652 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 6 + v 6)) ↔ (0 < (v 0 - v 1 - v 5 + 2 * v 6 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge319 (v : Vars) : (S v 1 1 5 < S v 0 1 6) ↔ sem2654 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 6 + v 12)) ↔ (0 < (v 1 + v 6 - v 7 - 2 * v 11 + v 12))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge320 (v : Vars) : (S v 1 2 5 < S v 0 2 6) ↔ sem2650 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 11 - v 16 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge321 (v : Vars) : (S v 1 3 5 < S v 0 3 6) ↔ sem2656 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 6 + v 21)) ↔ (0 < (v 3 + v 6 - v 9 - v 11 - v 20 + v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge322 (v : Vars) : (S v 0 5 6 < S v 1 5 5) ↔ sem2659 v := by
  change ((v 5 + v 6 + v 26) < (v 11 + v 11 + v 25)) ↔ ((v 5 + v 6 - 2 * v 11 - v 25 + v 26) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge323 (v : Vars) : (S v 0 6 6 < S v 1 5 6) ↔ sem2661 v := by
  change ((v 6 + v 6 + v 27) < (v 11 + v 12 + v 26)) ↔ ((2 * v 6 - v 11 - v 12 - v 26 + v 27) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge324 (v : Vars) : ((L v 0 + L v 6) < (L v 1 + L v 5)) ↔ sem2663 v := by
  change ((v 28 + v 34) < (v 29 + v 33)) ↔ ((v 28 - v 29 - v 33 + v 34) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge325 (v : Vars) : (S v 0 0 6 < S v 0 1 5) ↔ sem2651 v := by
  change ((v 0 + v 6 + v 6) < (v 1 + v 5 + v 11)) ↔ ((v 0 - v 1 - v 5 + 2 * v 6 - v 11) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge326 (v : Vars) : (S v 0 1 6 < S v 1 1 5) ↔ sem2653 v := by
  change ((v 1 + v 6 + v 12) < (v 7 + v 11 + v 11)) ↔ ((v 1 + v 6 - v 7 - 2 * v 11 + v 12) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge327 (v : Vars) : (S v 0 2 6 < S v 1 2 5) ↔ sem2649 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 11 + v 16)) ↔ ((v 2 + v 6 - v 8 - v 11 - v 16 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge328 (v : Vars) : (S v 0 3 6 < S v 1 3 5) ↔ sem2655 v := by
  change ((v 3 + v 6 + v 21) < (v 9 + v 11 + v 20)) ↔ ((v 3 + v 6 - v 9 - v 11 - v 20 + v 21) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge329 (v : Vars) : (S v 1 5 5 < S v 0 5 6) ↔ sem2660 v := by
  change ((v 11 + v 11 + v 25) < (v 5 + v 6 + v 26)) ↔ (0 < (v 5 + v 6 - 2 * v 11 - v 25 + v 26))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge330 (v : Vars) : (S v 1 5 6 < S v 0 6 6) ↔ sem2662 v := by
  change ((v 11 + v 12 + v 26) < (v 6 + v 6 + v 27)) ↔ (0 < (2 * v 6 - v 11 - v 12 - v 26 + v 27))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge331 (v : Vars) : ((L v 1 + L v 5) < (L v 0 + L v 6)) ↔ sem2664 v := by
  change ((v 29 + v 33) < (v 28 + v 34)) ↔ (0 < (v 28 - v 29 - v 33 + v 34))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge332 (v : Vars) : (S v 0 1 5 = S v 4 5 6) ↔ sem8238 v := by
  change ((v 1 + v 5 + v 11) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 5 + v 11 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 5 + v 11 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge333 (v : Vars) : (S v 2 4 6 < S v 0 1 2) ↔ sem2410 v := by
  change ((v 15 + v 17 + v 24) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 17 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge334 (v : Vars) : (S v 3 4 6 < S v 0 1 3) ↔ sem2416 v := by
  change ((v 19 + v 21 + v 24) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 21 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge335 (v : Vars) : (S v 4 4 6 < S v 0 1 4) ↔ sem2418 v := by
  change ((v 22 + v 24 + v 24) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge336 (v : Vars) : (S v 0 4 5 = S v 1 5 6) ↔ sem8240 v := by
  change ((v 4 + v 5 + v 23) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 5 - v 11 - v 12 + v 23 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 5 - v 11 - v 12 + v 23 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge337 (v : Vars) : (S v 1 2 6 < S v 0 2 4) ↔ sem2426 v := by
  change ((v 8 + v 12 + v 17) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 12 + v 15 - v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge338 (v : Vars) : (S v 1 3 6 < S v 0 3 4) ↔ sem2432 v := by
  change ((v 9 + v 12 + v 21) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 12 + v 19 - v 21))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge339 (v : Vars) : (S v 1 4 6 < S v 0 4 4) ↔ sem2434 v := by
  change ((v 10 + v 12 + v 24) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 12 + v 22 - v 24))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge340 (v : Vars) : (S v 0 5 6 = S v 1 4 5) ↔ sem8242 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 11 + v 23)) ↔ ¬ ((v 5 + v 6 - v 10 - v 11 - v 23 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 11 - v 23 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge341 (v : Vars) : (S v 1 2 4 < S v 0 2 6) ↔ sem2442 v := by
  change ((v 8 + v 10 + v 15) < (v 2 + v 6 + v 17)) ↔ (0 < (v 2 + v 6 - v 8 - v 10 - v 15 + v 17))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge342 (v : Vars) : (S v 0 2 6 < S v 1 2 4) ↔ sem2441 v := by
  change ((v 2 + v 6 + v 17) < (v 8 + v 10 + v 15)) ↔ ((v 2 + v 6 - v 8 - v 10 - v 15 + v 17) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge343 (v : Vars) : (S v 0 1 6 = S v 4 5 6) ↔ sem8245 v := by
  change ((v 1 + v 6 + v 12) = (v 23 + v 24 + v 26)) ↔ ¬ ((v 1 + v 6 + v 12 - v 23 - v 24 - v 26) < 0) ∧ ¬ (0 < (v 1 + v 6 + v 12 - v 23 - v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge344 (v : Vars) : (S v 0 4 5 < S v 0 0 1) ↔ sem2796 v := by
  change ((v 4 + v 5 + v 23) < (v 0 + v 1 + v 1)) ↔ (0 < (v 0 + 2 * v 1 - v 4 - v 5 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge345 (v : Vars) : (S v 1 4 5 < S v 0 1 1) ↔ sem2798 v := by
  change ((v 10 + v 11 + v 23) < (v 1 + v 1 + v 7)) ↔ (0 < (2 * v 1 + v 7 - v 10 - v 11 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge346 (v : Vars) : (S v 2 4 5 < S v 0 1 2) ↔ sem2800 v := by
  change ((v 15 + v 16 + v 23) < (v 1 + v 2 + v 8)) ↔ (0 < (v 1 + v 2 + v 8 - v 15 - v 16 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge347 (v : Vars) : (S v 3 4 5 < S v 0 1 3) ↔ sem2794 v := by
  change ((v 19 + v 20 + v 23) < (v 1 + v 3 + v 9)) ↔ (0 < (v 1 + v 3 + v 9 - v 19 - v 20 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge348 (v : Vars) : (S v 4 4 5 < S v 0 1 4) ↔ sem2802 v := by
  change ((v 22 + v 23 + v 23) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 + v 10 - v 22 - 2 * v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge349 (v : Vars) : (S v 4 5 5 < S v 0 1 5) ↔ sem2804 v := by
  change ((v 23 + v 23 + v 25) < (v 1 + v 5 + v 11)) ↔ (0 < (v 1 + v 5 + v 11 - 2 * v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge350 (v : Vars) : ((L v 0 + L v 1) < (L v 4 + L v 5)) ↔ sem2807 v := by
  change ((v 28 + v 29) < (v 32 + v 33)) ↔ ((v 28 + v 29 - v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge351 (v : Vars) : (S v 0 4 6 = S v 1 5 6) ↔ sem8247 v := by
  change ((v 4 + v 6 + v 24) = (v 11 + v 12 + v 26)) ↔ ¬ ((v 4 + v 6 - v 11 - v 12 + v 24 - v 26) < 0) ∧ ¬ (0 < (v 4 + v 6 - v 11 - v 12 + v 24 - v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
theorem atomBridge352 (v : Vars) : (S v 0 1 5 < S v 0 0 4) ↔ sem2812 v := by
  change ((v 1 + v 5 + v 11) < (v 0 + v 4 + v 4)) ↔ (0 < (v 0 - v 1 + 2 * v 4 - v 5 - v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge353 (v : Vars) : (S v 1 1 5 < S v 0 1 4) ↔ sem2814 v := by
  change ((v 7 + v 11 + v 11) < (v 1 + v 4 + v 10)) ↔ (0 < (v 1 + v 4 - v 7 + v 10 - 2 * v 11))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge354 (v : Vars) : (S v 1 2 5 < S v 0 2 4) ↔ sem2816 v := by
  change ((v 8 + v 11 + v 16) < (v 2 + v 4 + v 15)) ↔ (0 < (v 2 + v 4 - v 8 - v 11 + v 15 - v 16))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge355 (v : Vars) : (S v 1 3 5 < S v 0 3 4) ↔ sem2810 v := by
  change ((v 9 + v 11 + v 20) < (v 3 + v 4 + v 19)) ↔ (0 < (v 3 + v 4 - v 9 - v 11 + v 19 - v 20))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge356 (v : Vars) : (S v 1 4 5 < S v 0 4 4) ↔ sem2818 v := by
  change ((v 10 + v 11 + v 23) < (v 4 + v 4 + v 22)) ↔ (0 < (2 * v 4 - v 10 - v 11 + v 22 - v 23))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge357 (v : Vars) : (S v 1 5 5 < S v 0 4 5) ↔ sem2820 v := by
  change ((v 11 + v 11 + v 25) < (v 4 + v 5 + v 23)) ↔ (0 < (v 4 + v 5 - 2 * v 11 + v 23 - v 25))
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge358 (v : Vars) : ((L v 0 + L v 4) < (L v 1 + L v 5)) ↔ sem2823 v := by
  change ((v 28 + v 32) < (v 29 + v 33)) ↔ ((v 28 - v 29 + v 32 - v 33) < 0)
  constructor <;> intro h <;> linarith only [h]
theorem atomBridge359 (v : Vars) : (S v 0 5 6 = S v 1 4 6) ↔ sem8249 v := by
  change ((v 5 + v 6 + v 26) = (v 10 + v 12 + v 24)) ↔ ¬ ((v 5 + v 6 - v 10 - v 12 - v 24 + v 26) < 0) ∧ ¬ (0 < (v 5 + v 6 - v 10 - v 12 - v 24 + v 26))
  constructor
  · intro h
    constructor <;> intro n <;> linarith only [h,n]
  · rintro ⟨n,p⟩
    have h1 := le_of_not_gt n
    have h2 := le_of_not_gt p
    linarith only [h1,h2]
end E827Hard.M34343976960
