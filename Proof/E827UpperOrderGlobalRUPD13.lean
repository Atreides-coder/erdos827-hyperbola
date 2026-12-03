module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3769 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c2964 : C2964 P)
    : C3769 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c2964 arg4 u0 arg1 arg0 arg3 arg2 u1

private theorem r3770 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2971 : C2971 P)
    : C3770 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c2971 u0 arg0 arg1 arg2

private theorem r3771 (P : Nat → Prop)
    (c3180 : C3180 P)
    (c3350 : C3350 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c916 : C916 P)
    (c3064 : C3064 P)
    (c3666 : C3666 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c3426 : C3426 P)
    (c947 : C947 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
    (c51 : C51 P)
    (c3352 : C3352 P)
    (c3308 : C3308 P)
    (c3309 : C3309 P)
    (c3311 : C3311 P)
    (c3312 : C3312 P)
    (c3313 : C3313 P)
    (c3314 : C3314 P)
    (c3315 : C3315 P)
    (c3316 : C3316 P)
    (c3317 : C3317 P)
    (c3318 : C3318 P)
    (c3320 : C3320 P)
    (c3307 : C3307 P)
    (c3310 : C3310 P)
    (c3107 : C3107 P)
    (c1905 : C1905 P)
    (c1299 : C1299 P)
    (c2415 : C2415 P)
    (c3135 : C3135 P)
    (c3169 : C3169 P)
    (c3306 : C3306 P)
    (c1300 : C1300 P)
    (c935 : C935 P)
    (c3138 : C3138 P)
    : C3771 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 237 := Classical.byContradiction fun opp => c3180 arg1 opp arg3
  have u1 : ¬ P 433 := fun opp => c3350 opp u0
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u5 : P 12 := Classical.byContradiction fun opp => c23 u4 opp
  have u6 : ¬ P 294 := fun opp => c3247 opp u4 u5
  have u7 : ¬ P 288 := fun opp => c3243 opp u5 u4
  have u8 : ¬ P 286 := fun opp => c3242 opp u5 u4
  have u9 : ¬ P 284 := fun opp => c3241 opp u5 u4
  have u10 : P 23 := Classical.byContradiction fun opp => c42 u3 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u10 opp
  have u12 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c57 u12 opp
  have u14 : P 13 := Classical.byContradiction fun opp => c22 u4 opp
  have u15 : P 14 := Classical.byContradiction fun opp => c28 u14 opp
  have u16 : ¬ P 314 := fun opp => c3261 opp u14 u15
  have u17 : ¬ P 312 := fun opp => c3436 opp u15
  have u18 : ¬ P 298 := fun opp => c3251 opp u14 u15
  have u19 : ¬ P 310 := fun opp => c3259 opp u14 u15
  have u20 : ¬ P 297 := fun opp => c1295 arg2 opp u5
  have u21 : ¬ P 306 := fun opp => c3257 opp u14 u15
  have u22 : ¬ P 305 := fun opp => c1294 arg2 opp u15
  have u23 : ¬ P 304 := fun opp => c3256 opp u14 u15
  have u24 : ¬ P 308 := fun opp => c3258 opp u14 u15
  have u25 : ¬ P 299 := fun opp => c3252 opp u14 u15
  have u26 : ¬ P 296 := fun opp => c3250 opp u14 u15
  have u27 : ¬ P 295 := fun opp => c3249 opp u14 u15
  have u28 : ¬ P 300 := fun opp => c3253 opp u14 u15
  have u29 : ¬ P 303 := fun opp => c3447 opp u15
  have u30 : ¬ P 309 := fun opp => c3424 arg2 opp
  have u31 : ¬ P 302 := fun opp => c3254 opp u14 u15
  have u32 : ¬ P 301 := fun opp => c3184 opp arg2 arg3
  have u33 : P 313 := Classical.byContradiction fun opp => c3248 opp u32 u31 u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u17 u16
  have u34 : ¬ P 293 := fun opp => c1342 u33 opp u13
  have u35 : ¬ P 283 := fun opp => c3469 opp u5
  have u36 : ¬ P 291 := fun opp => c3462 opp u5
  have u37 : ¬ P 292 := fun opp => c3461 opp u5
  have u38 : ¬ P 278 := fun opp => c3236 opp u5 u4
  have u39 : P 16 := Classical.byContradiction fun opp => c27 u14 opp
  have u40 : P 17 := Classical.byContradiction fun opp => c35 u39 opp
  have u41 : ¬ P 281 := fun opp => c1297 arg2 opp u40
  have u42 : ¬ P 282 := fun opp => c3239 opp u5 u4
  have u43 : ¬ P 276 := fun opp => c3235 opp u5 u4
  have u44 : ¬ P 275 := fun opp => c3234 opp u4 u5
  have u45 : ¬ P 280 := fun opp => c3238 opp u5 u4
  have u46 : ¬ P 279 := fun opp => c3237 opp u4 u5
  have u47 : ¬ P 285 := fun opp => c1296 arg2 opp u12
  have u48 : ¬ P 290 := fun opp => c3244 opp u5 u4
  have u49 : ¬ P 289 := fun opp => c3665 u33 opp u12
  have u50 : P 277 := Classical.byContradiction fun opp => c3233 u49 opp u48 u47 u46 u45 u44 u43 u42 u41 u38 u37 u36 u35 u34 u9 u8 u7 u6
  have u51 : ¬ P 425 := fun opp => c916 opp u50 u3
  have u52 : ¬ P 4 := fun opp => c3064 u33 opp
  have u53 : ¬ P 229 := fun opp => c3666 u33 opp u10
  have u54 : P 24 := Classical.byContradiction fun opp => c46 u10 opp
  have u55 : ¬ P 233 := fun opp => c1347 u33 opp u54
  have u56 : ¬ P 181 := fun opp => c3426 arg2 opp
  have u57 : ¬ P 417 := fun opp => c947 opp arg2 u5
  have u58 : ¬ P 2 := fun opp => c3105 opp arg3
  have u59 : ¬ P 234 := fun opp => c1671 opp u10 u58
  have u60 : P 27 := Classical.byContradiction fun opp => c51 u11 opp
  have u61 : ¬ P 432 := fun opp => c3352 u60 opp
  have u62 : ¬ P 416 := fun opp => c3308 opp u11 u60
  have u63 : ¬ P 418 := fun opp => c3309 opp u11 u60
  have u64 : ¬ P 420 := fun opp => c3311 opp u11 u60
  have u65 : ¬ P 422 := fun opp => c3312 opp u11 u60
  have u66 : ¬ P 423 := fun opp => c3313 opp u11 u60
  have u67 : ¬ P 424 := fun opp => c3314 opp u11 u60
  have u68 : ¬ P 426 := fun opp => c3315 opp u11 u60
  have u69 : ¬ P 428 := fun opp => c3316 opp u11 u60
  have u70 : ¬ P 430 := fun opp => c3317 opp u11 u60
  have u71 : ¬ P 431 := fun opp => c3318 opp u11 u60
  have u72 : ¬ P 434 := fun opp => c3320 opp u11 u60
  have u73 : ¬ P 415 := fun opp => c3307 opp u11 u60
  have u74 : ¬ P 419 := fun opp => c3310 u11 opp u60
  have u75 : ¬ P 3 := fun opp => c3107 opp arg0 arg3
  have u76 : ¬ P 177 := fun opp => c1905 opp arg0 u52
  have u77 : ¬ P 225 := fun opp => c1299 arg2 opp arg0
  have u78 : ¬ P 429 := fun opp => c2415 opp arg1 arg0 u75
  have u79 : ¬ P 6 := fun opp => c3135 opp u76 arg0 u56 arg3
  have u80 : P 7 := Classical.byContradiction fun opp => c3169 arg0 opp u55 u53 u77 u59
  have u81 : P 421 := Classical.byContradiction fun opp => c3306 opp u78 u63 u72 u74 u64 u73 u62 u67 u51 u68 u57 u69 u1 u70 u65 u61 u71 u66
  have u82 : ¬ P 217 := fun opp => c1300 arg2 opp u80
  have u83 : ¬ P 221 := fun opp => c935 u81 opp u79
  exact c3138 u80 u77 u82 u83 u55 arg0 u53 u59

private theorem r3772 (P : Nat → Prop)
    (c20 : C20 P)
    (c22 : C22 P)
    (c3424 : C3424 P)
    (c28 : C28 P)
    (c1294 : C1294 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3181 : C3181 P)
    (c3660 : C3660 P)
    (c3425 : C3425 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c432 : C432 P)
    (c426 : C426 P)
    (c423 : C423 P)
    (c420 : C420 P)
    (c417 : C417 P)
    (c414 : C414 P)
    (c411 : C411 P)
    (c408 : C408 P)
    (c405 : C405 P)
    (c1503 : C1503 P)
    (c1531 : C1531 P)
    (c1505 : C1505 P)
    (c1519 : C1519 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c3186 : C3186 P)
    (c402 : C402 P)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3183 : C3183 P)
    : C3772 P := by
  intro arg0 arg1 arg2
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u1 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u2 : ¬ P 309 := fun opp => c3424 arg1 opp
  have u3 : P 14 := Classical.byContradiction fun opp => c28 u1 opp
  have u4 : ¬ P 305 := fun opp => c1294 arg1 opp u3
  have u5 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u6 : ¬ P 297 := fun opp => c1295 arg1 opp u5
  have u7 : ¬ P 265 := fun opp => c3181 opp u6 u4 u2 u1
  have u8 : ¬ P 257 := fun opp => c3660 arg1 opp u5
  have u9 : ¬ P 261 := fun opp => c3425 arg1 opp
  have u10 : P 16 := Classical.byContradiction fun opp => c27 u1 opp
  have u11 : P 17 := Classical.byContradiction fun opp => c35 u10 opp
  have u12 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u13 : P 21 := Classical.byContradiction fun opp => c41 u12 opp
  have u14 : P 23 := Classical.byContradiction fun opp => c42 u13 opp
  have u15 : P 26 := Classical.byContradiction fun opp => c45 u14 opp
  have u16 : P 30 := Classical.byContradiction fun opp => c50 u15 opp
  have u17 : P 31 := Classical.byContradiction fun opp => c57 u16 opp
  have u18 : ¬ P 274 := fun opp => c432 opp arg2 u5 u3 u11 u17
  have u19 : ¬ P 270 := fun opp => c426 opp arg2 u5 u3 u11 u17
  have u20 : ¬ P 268 := fun opp => c423 opp arg2 u5 u3 u11 u17
  have u21 : ¬ P 266 := fun opp => c420 opp arg2 u5 u3 u11 u17
  have u22 : ¬ P 264 := fun opp => c417 opp arg2 u5 u3 u11 u17
  have u23 : ¬ P 262 := fun opp => c414 opp arg2 u5 u3 u11 u17
  have u24 : ¬ P 260 := fun opp => c411 opp arg2 u5 u3 u11 u17
  have u25 : ¬ P 258 := fun opp => c408 opp arg2 u5 u3 u11 u17
  have u26 : ¬ P 256 := fun opp => c405 opp arg2 u5 u3 u11 u17
  have u27 : ¬ P 272 := fun opp => c1503 opp u17 u5
  have u28 : ¬ P 263 := fun opp => c1531 opp u11 u5
  have u29 : ¬ P 271 := fun opp => c1505 opp u11 u5
  have u30 : ¬ P 267 := fun opp => c1519 opp u11 u3
  have u31 : ¬ P 255 := fun opp => c1565 opp u3 u5
  have u32 : ¬ P 259 := fun opp => c1542 opp u3 u5
  have u33 : ¬ P 273 := fun opp => c3186 opp arg0 arg1 arg2
  have u34 : P 269 := Classical.byContradiction fun opp => c402 u31 u26 u8 u25 u32 u24 u9 u23 u28 u22 u7 u21 u30 u20 opp u19 u29 u27 u33 u18
  have u35 : ¬ P 8 := fun opp => c3771 opp u34 arg1 arg2
  have u36 : ¬ P 7 := fun opp => c15 opp u35
  exact c3183 u35 u36 arg0 arg1 arg2

private theorem r3773 (P : Nat → Prop)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c3426 : C3426 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c2839 : C2839 P)
    (c2838 : C2838 P)
    (c1152 : C1152 P)
    (c1149 : C1149 P)
    (c1147 : C1147 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2556 : C2556 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c35 : C35 P)
    (c1904 : C1904 P)
    (c1896 : C1896 P)
    (c51 : C51 P)
    (c1882 : C1882 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c3772 : C3772 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c1866 : C1866 P)
    (c1862 : C1862 P)
    (c1847 : C1847 P)
    (c1842 : C1842 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c3128 : C3128 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c1817 : C1817 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2186 : C2186 P)
    (c838 : C838 P)
    (c2168 : C2168 P)
    (c1662 : C1662 P)
    (c61 : C61 P)
    (c2963 : C2963 P)
    (c3698 : C3698 P)
    (c3561 : C3561 P)
    (c3717 : C3717 P)
    (c278 : C278 P)
    : C3773 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : ¬ P 8 := fun opp => c3771 opp arg4 arg5 arg6
  have u1 : ¬ P 7 := fun opp => c15 opp u0
  have u2 : ¬ P 2 := fun opp => c3105 opp arg6
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg6 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 181 := fun opp => c3426 arg5 opp
  have u10 : P 11 := Classical.byContradiction fun opp => c20 arg6 opp
  have u11 : P 13 := Classical.byContradiction fun opp => c22 u10 opp
  have u12 : P 14 := Classical.byContradiction fun opp => c28 u11 opp
  have u13 : ¬ P 314 := fun opp => c3261 opp u11 u12
  have u14 : ¬ P 312 := fun opp => c3436 opp u12
  have u15 : ¬ P 298 := fun opp => c3251 opp u11 u12
  have u16 : ¬ P 310 := fun opp => c3259 opp u11 u12
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u10 opp
  have u18 : ¬ P 297 := fun opp => c1295 arg5 opp u17
  have u19 : ¬ P 306 := fun opp => c3257 opp u11 u12
  have u20 : ¬ P 305 := fun opp => c1294 arg5 opp u12
  have u21 : ¬ P 304 := fun opp => c3256 opp u11 u12
  have u22 : ¬ P 308 := fun opp => c3258 opp u11 u12
  have u23 : ¬ P 299 := fun opp => c3252 opp u11 u12
  have u24 : ¬ P 296 := fun opp => c3250 opp u11 u12
  have u25 : ¬ P 295 := fun opp => c3249 opp u11 u12
  have u26 : ¬ P 300 := fun opp => c3253 opp u11 u12
  have u27 : ¬ P 303 := fun opp => c3447 opp u12
  have u28 : ¬ P 309 := fun opp => c3424 arg5 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u11 u12
  have u30 : ¬ P 301 := fun opp => c3184 opp arg5 arg6
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u16 u15 u14 u13
  have u32 : ¬ P 4 := fun opp => c3064 u31 opp
  have u33 : ¬ P 5 := fun opp => c3162 opp u32 u9 arg6
  have u34 : P 16 := Classical.byContradiction fun opp => c27 u11 opp
  have u35 : ¬ P 345 := fun opp => c3740 opp arg4 u34 u33
  have u36 : P 237 := Classical.byContradiction fun opp => c3180 arg4 opp arg6
  have u37 : ¬ P 349 := fun opp => c3642 opp u1 arg4
  have u38 : P 353 := Classical.byContradiction fun opp => c3144 u36 u35 opp u37 u4
  have u39 : ¬ P 43 := fun opp => c2839 u38 opp u8 u3 u1
  have u40 : ¬ P 47 := fun opp => c2838 u38 opp u8 u32 u1
  have u41 : ¬ P 51 := fun opp => c1152 u38 opp u1
  have u42 : ¬ P 112 := fun opp => c1149 u38 opp u10
  have u43 : ¬ P 192 := fun opp => c1147 u38 opp u10
  have u44 : ¬ P 6 := fun opp => c13 opp u0
  have u45 : ¬ P 3 := fun opp => c6 opp u44
  have u46 : ¬ P 107 := fun opp => c2556 arg5 opp u45 u0
  have u47 : ¬ P 95 := fun opp => c2199 opp u3 u1
  have u48 : ¬ P 99 := fun opp => c2191 opp u3 u1
  have u49 : P 17 := Classical.byContradiction fun opp => c35 u34 opp
  have u50 : ¬ P 177 := fun opp => c1904 opp u49 u44
  have u51 : ¬ P 178 := fun opp => c1896 opp u49 u44
  have u52 : P 27 := Classical.byContradiction fun opp => c51 u7 opp
  have u53 : ¬ P 182 := fun opp => c1882 opp u52 u44
  have u54 : ¬ P 175 := fun opp => c1910 opp u32 u0
  have u55 : ¬ P 179 := fun opp => c1892 opp u32 u0
  have u56 : ¬ P 176 := fun opp => c1908 opp u44 u0
  have u57 : ¬ P 180 := fun opp => c1890 opp u44 u0
  have u58 : ¬ P 44 := fun opp => c3772 opp arg5 arg6
  have u59 : ¬ P 0 := fun opp => c1 opp u3
  have u60 : ¬ P 35 := fun opp => c2393 opp u59 u32
  have u61 : ¬ P 39 := fun opp => c2385 opp u59 u32
  have u62 : ¬ P 185 := fun opp => c1866 opp u49 u32
  have u63 : ¬ P 186 := fun opp => c1862 opp u49 u32
  have u64 : ¬ P 189 := fun opp => c1847 opp u49 u32
  have u65 : ¬ P 190 := fun opp => c1842 opp u49 u32
  have u66 : ¬ P 36 := fun opp => c2391 opp u3 u32
  have u67 : ¬ P 40 := fun opp => c2383 opp u3 u32
  have u68 : ¬ P 193 := fun opp => c3128 opp arg6
  have u69 : ¬ P 49 := fun opp => c2362 opp arg6 u59
  have u70 : ¬ P 50 := fun opp => c2359 opp arg6 u59
  have u71 : ¬ P 37 := fun opp => c2388 opp arg6 u3
  have u72 : ¬ P 38 := fun opp => c2386 opp arg6 u3
  have u73 : ¬ P 53 := fun opp => c2353 opp arg6 u3
  have u74 : ¬ P 54 := fun opp => c2351 opp arg6 u3
  have u75 : ¬ P 41 := fun opp => c2380 opp u4 u3
  have u76 : ¬ P 42 := fun opp => c2378 opp u4 u3
  have u77 : ¬ P 45 := fun opp => c2371 opp u4 u3
  have u78 : ¬ P 46 := fun opp => c2368 opp u4 u3
  have u79 : ¬ P 194 := fun opp => c1817 opp u4 u3
  have u80 : ¬ P 97 := fun opp => c2197 opp u11 u2
  have u81 : ¬ P 98 := fun opp => c2193 opp u11 u2
  have u82 : ¬ P 102 := fun opp => c2186 opp u6 u2
  have u83 : ¬ P 52 := fun opp => c838 arg0 opp
  have u84 : ¬ P 108 := fun opp => c2168 opp arg0 u10
  have u85 : ¬ P 104 := fun opp => c1662 u36 opp arg0
  have u86 : P 48 := Classical.byContradiction fun opp => c61 u60 u66 u71 u72 u61 u67 u75 u76 u39 u58 u77 u78 u40 opp u69 u70 u41 u83 u73 u74
  have u87 : P 103 := Classical.byContradiction fun opp => c2963 u6 u47 u48 u85 arg1 opp u46 u84 u42 u1 u2 u82 u80 u81
  have u88 : ¬ P 188 := fun opp => c3698 opp u36 u86
  have u89 : ¬ P 183 := fun opp => c3561 opp u87
  have u90 : ¬ P 187 := fun opp => c3717 opp u87 u32
  exact c278 u54 u56 u50 u51 u55 u57 u9 u53 u89 arg3 u62 u63 u90 u88 u64 u65 arg2 u43 u68 u79

private theorem r3774 (P : Nat → Prop)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c3426 : C3426 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c2839 : C2839 P)
    (c2838 : C2838 P)
    (c2500 : C2500 P)
    (c2499 : C2499 P)
    (c1152 : C1152 P)
    (c1150 : C1150 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2556 : C2556 P)
    (c2276 : C2276 P)
    (c2269 : C2269 P)
    (c43 : C43 P)
    (c2256 : C2256 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c2211 : C2211 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c3772 : C3772 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c57 : C57 P)
    (c3561 : C3561 P)
    (c1876 : C1876 P)
    (c1877 : C1877 P)
    (c3152 : C3152 P)
    (c3166 : C3166 P)
    (c61 : C61 P)
    : C3774 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : ¬ P 8 := fun opp => c3771 opp arg5 arg6 arg7
  have u1 : ¬ P 7 := fun opp => c15 opp u0
  have u2 : ¬ P 2 := fun opp => c3105 opp arg7
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg7 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 181 := fun opp => c3426 arg6 opp
  have u10 : P 11 := Classical.byContradiction fun opp => c20 arg7 opp
  have u11 : P 13 := Classical.byContradiction fun opp => c22 u10 opp
  have u12 : P 14 := Classical.byContradiction fun opp => c28 u11 opp
  have u13 : ¬ P 314 := fun opp => c3261 opp u11 u12
  have u14 : ¬ P 312 := fun opp => c3436 opp u12
  have u15 : ¬ P 298 := fun opp => c3251 opp u11 u12
  have u16 : ¬ P 310 := fun opp => c3259 opp u11 u12
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u10 opp
  have u18 : ¬ P 297 := fun opp => c1295 arg6 opp u17
  have u19 : ¬ P 306 := fun opp => c3257 opp u11 u12
  have u20 : ¬ P 305 := fun opp => c1294 arg6 opp u12
  have u21 : ¬ P 304 := fun opp => c3256 opp u11 u12
  have u22 : ¬ P 308 := fun opp => c3258 opp u11 u12
  have u23 : ¬ P 299 := fun opp => c3252 opp u11 u12
  have u24 : ¬ P 296 := fun opp => c3250 opp u11 u12
  have u25 : ¬ P 295 := fun opp => c3249 opp u11 u12
  have u26 : ¬ P 300 := fun opp => c3253 opp u11 u12
  have u27 : ¬ P 303 := fun opp => c3447 opp u12
  have u28 : ¬ P 309 := fun opp => c3424 arg6 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u11 u12
  have u30 : ¬ P 301 := fun opp => c3184 opp arg6 arg7
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u16 u15 u14 u13
  have u32 : ¬ P 4 := fun opp => c3064 u31 opp
  have u33 : ¬ P 5 := fun opp => c3162 opp u32 u9 arg7
  have u34 : P 16 := Classical.byContradiction fun opp => c27 u11 opp
  have u35 : ¬ P 345 := fun opp => c3740 opp arg5 u34 u33
  have u36 : P 237 := Classical.byContradiction fun opp => c3180 arg5 opp arg7
  have u37 : ¬ P 349 := fun opp => c3642 opp u1 arg5
  have u38 : P 353 := Classical.byContradiction fun opp => c3144 u36 u35 opp u37 u4
  have u39 : ¬ P 43 := fun opp => c2839 u38 opp u8 u3 u1
  have u40 : ¬ P 47 := fun opp => c2838 u38 opp u8 u32 u1
  have u41 : ¬ P 63 := fun opp => c2500 u38 opp u3 u1
  have u42 : ¬ P 67 := fun opp => c2499 u38 opp u32 u1
  have u43 : ¬ P 51 := fun opp => c1152 u38 opp u1
  have u44 : ¬ P 71 := fun opp => c1150 u38 opp u1
  have u45 : ¬ P 6 := fun opp => c13 opp u0
  have u46 : ¬ P 3 := fun opp => c6 opp u45
  have u47 : ¬ P 107 := fun opp => c2556 arg6 opp u46 u0
  have u48 : ¬ P 77 := fun opp => c2276 opp u17 u46
  have u49 : ¬ P 78 := fun opp => c2269 opp u17 u46
  have u50 : P 22 := Classical.byContradiction fun opp => c43 u5 opp
  have u51 : ¬ P 82 := fun opp => c2256 opp u50 u46
  have u52 : ¬ P 96 := fun opp => c2198 opp u2 u1
  have u53 : ¬ P 100 := fun opp => c2190 opp u2 u1
  have u54 : ¬ P 95 := fun opp => c2199 opp u3 u1
  have u55 : ¬ P 99 := fun opp => c2191 opp u3 u1
  have u56 : ¬ P 93 := fun opp => c2211 opp u50 u45
  have u57 : ¬ P 0 := fun opp => c1 opp u3
  have u58 : ¬ P 75 := fun opp => c2281 opp u57 u45
  have u59 : ¬ P 79 := fun opp => c2265 opp u57 u45
  have u60 : ¬ P 76 := fun opp => c2279 opp u46 u45
  have u61 : ¬ P 80 := fun opp => c2263 opp u46 u45
  have u62 : ¬ P 44 := fun opp => c3772 opp arg6 arg7
  have u63 : ¬ P 55 := fun opp => c2349 opp u57 u33
  have u64 : ¬ P 59 := fun opp => c2333 opp u57 u33
  have u65 : ¬ P 56 := fun opp => c2347 opp u2 u33
  have u66 : ¬ P 60 := fun opp => c2331 opp u2 u33
  have u67 : ¬ P 35 := fun opp => c2393 opp u57 u32
  have u68 : ¬ P 39 := fun opp => c2385 opp u57 u32
  have u69 : ¬ P 36 := fun opp => c2391 opp u3 u32
  have u70 : ¬ P 40 := fun opp => c2383 opp u3 u32
  have u71 : ¬ P 49 := fun opp => c2362 opp arg7 u57
  have u72 : ¬ P 50 := fun opp => c2359 opp arg7 u57
  have u73 : ¬ P 37 := fun opp => c2388 opp arg7 u3
  have u74 : ¬ P 38 := fun opp => c2386 opp arg7 u3
  have u75 : ¬ P 53 := fun opp => c2353 opp arg7 u3
  have u76 : ¬ P 54 := fun opp => c2351 opp arg7 u3
  have u77 : ¬ P 41 := fun opp => c2380 opp u4 u3
  have u78 : ¬ P 42 := fun opp => c2378 opp u4 u3
  have u79 : ¬ P 45 := fun opp => c2371 opp u4 u3
  have u80 : ¬ P 46 := fun opp => c2368 opp u4 u3
  have u81 : P 31 := Classical.byContradiction fun opp => c57 u8 opp
  have u82 : ¬ P 103 := fun opp => c3561 arg0 opp
  have u83 : ¬ P 87 := fun opp => c1876 arg0 opp u81
  have u84 : ¬ P 83 := fun opp => c1877 arg0 opp u81
  have u85 : ¬ P 48 := fun opp => c3152 opp arg1 u82 u47 arg2 u42 u63 u64 u65 u66 u41 u52 u53 u54 u55 u44 arg7
  have u86 : ¬ P 52 := fun opp => c3166 opp u48 u49 u51 u56 u58 u59 u60 u61 u83 u84 arg3 arg4 arg7
  exact c61 u67 u69 u73 u74 u68 u70 u77 u78 u39 u62 u79 u80 u40 u85 u71 u72 u43 u86 u75 u76

private theorem r3775 (P : Nat → Prop)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c3426 : C3426 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c2839 : C2839 P)
    (c2838 : C2838 P)
    (c2500 : C2500 P)
    (c2499 : C2499 P)
    (c1152 : C1152 P)
    (c1150 : C1150 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2556 : C2556 P)
    (c2276 : C2276 P)
    (c2269 : C2269 P)
    (c43 : C43 P)
    (c2256 : C2256 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c2211 : C2211 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c3772 : C3772 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c57 : C57 P)
    (c806 : C806 P)
    (c1857 : C1857 P)
    (c3717 : C3717 P)
    (c3166 : C3166 P)
    (c3152 : C3152 P)
    (c61 : C61 P)
    : C3775 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : ¬ P 8 := fun opp => c3771 opp arg5 arg6 arg7
  have u1 : ¬ P 7 := fun opp => c15 opp u0
  have u2 : ¬ P 2 := fun opp => c3105 opp arg7
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg7 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 181 := fun opp => c3426 arg6 opp
  have u10 : P 11 := Classical.byContradiction fun opp => c20 arg7 opp
  have u11 : P 13 := Classical.byContradiction fun opp => c22 u10 opp
  have u12 : P 14 := Classical.byContradiction fun opp => c28 u11 opp
  have u13 : ¬ P 314 := fun opp => c3261 opp u11 u12
  have u14 : ¬ P 312 := fun opp => c3436 opp u12
  have u15 : ¬ P 298 := fun opp => c3251 opp u11 u12
  have u16 : ¬ P 310 := fun opp => c3259 opp u11 u12
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u10 opp
  have u18 : ¬ P 297 := fun opp => c1295 arg6 opp u17
  have u19 : ¬ P 306 := fun opp => c3257 opp u11 u12
  have u20 : ¬ P 305 := fun opp => c1294 arg6 opp u12
  have u21 : ¬ P 304 := fun opp => c3256 opp u11 u12
  have u22 : ¬ P 308 := fun opp => c3258 opp u11 u12
  have u23 : ¬ P 299 := fun opp => c3252 opp u11 u12
  have u24 : ¬ P 296 := fun opp => c3250 opp u11 u12
  have u25 : ¬ P 295 := fun opp => c3249 opp u11 u12
  have u26 : ¬ P 300 := fun opp => c3253 opp u11 u12
  have u27 : ¬ P 303 := fun opp => c3447 opp u12
  have u28 : ¬ P 309 := fun opp => c3424 arg6 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u11 u12
  have u30 : ¬ P 301 := fun opp => c3184 opp arg6 arg7
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u16 u15 u14 u13
  have u32 : ¬ P 4 := fun opp => c3064 u31 opp
  have u33 : ¬ P 5 := fun opp => c3162 opp u32 u9 arg7
  have u34 : P 16 := Classical.byContradiction fun opp => c27 u11 opp
  have u35 : ¬ P 345 := fun opp => c3740 opp arg5 u34 u33
  have u36 : P 237 := Classical.byContradiction fun opp => c3180 arg5 opp arg7
  have u37 : ¬ P 349 := fun opp => c3642 opp u1 arg5
  have u38 : P 353 := Classical.byContradiction fun opp => c3144 u36 u35 opp u37 u4
  have u39 : ¬ P 43 := fun opp => c2839 u38 opp u8 u3 u1
  have u40 : ¬ P 47 := fun opp => c2838 u38 opp u8 u32 u1
  have u41 : ¬ P 63 := fun opp => c2500 u38 opp u3 u1
  have u42 : ¬ P 67 := fun opp => c2499 u38 opp u32 u1
  have u43 : ¬ P 51 := fun opp => c1152 u38 opp u1
  have u44 : ¬ P 71 := fun opp => c1150 u38 opp u1
  have u45 : ¬ P 6 := fun opp => c13 opp u0
  have u46 : ¬ P 3 := fun opp => c6 opp u45
  have u47 : ¬ P 107 := fun opp => c2556 arg6 opp u46 u0
  have u48 : ¬ P 77 := fun opp => c2276 opp u17 u46
  have u49 : ¬ P 78 := fun opp => c2269 opp u17 u46
  have u50 : P 22 := Classical.byContradiction fun opp => c43 u5 opp
  have u51 : ¬ P 82 := fun opp => c2256 opp u50 u46
  have u52 : ¬ P 96 := fun opp => c2198 opp u2 u1
  have u53 : ¬ P 100 := fun opp => c2190 opp u2 u1
  have u54 : ¬ P 95 := fun opp => c2199 opp u3 u1
  have u55 : ¬ P 99 := fun opp => c2191 opp u3 u1
  have u56 : ¬ P 93 := fun opp => c2211 opp u50 u45
  have u57 : ¬ P 0 := fun opp => c1 opp u3
  have u58 : ¬ P 75 := fun opp => c2281 opp u57 u45
  have u59 : ¬ P 79 := fun opp => c2265 opp u57 u45
  have u60 : ¬ P 76 := fun opp => c2279 opp u46 u45
  have u61 : ¬ P 80 := fun opp => c2263 opp u46 u45
  have u62 : ¬ P 44 := fun opp => c3772 opp arg6 arg7
  have u63 : ¬ P 55 := fun opp => c2349 opp u57 u33
  have u64 : ¬ P 59 := fun opp => c2333 opp u57 u33
  have u65 : ¬ P 56 := fun opp => c2347 opp u2 u33
  have u66 : ¬ P 60 := fun opp => c2331 opp u2 u33
  have u67 : ¬ P 35 := fun opp => c2393 opp u57 u32
  have u68 : ¬ P 39 := fun opp => c2385 opp u57 u32
  have u69 : ¬ P 36 := fun opp => c2391 opp u3 u32
  have u70 : ¬ P 40 := fun opp => c2383 opp u3 u32
  have u71 : ¬ P 49 := fun opp => c2362 opp arg7 u57
  have u72 : ¬ P 50 := fun opp => c2359 opp arg7 u57
  have u73 : ¬ P 37 := fun opp => c2388 opp arg7 u3
  have u74 : ¬ P 38 := fun opp => c2386 opp arg7 u3
  have u75 : ¬ P 53 := fun opp => c2353 opp arg7 u3
  have u76 : ¬ P 54 := fun opp => c2351 opp arg7 u3
  have u77 : ¬ P 41 := fun opp => c2380 opp u4 u3
  have u78 : ¬ P 42 := fun opp => c2378 opp u4 u3
  have u79 : ¬ P 45 := fun opp => c2371 opp u4 u3
  have u80 : ¬ P 46 := fun opp => c2368 opp u4 u3
  have u81 : P 31 := Classical.byContradiction fun opp => c57 u8 opp
  have u82 : ¬ P 83 := fun opp => c806 arg0 opp
  have u83 : ¬ P 87 := fun opp => c1857 arg0 opp u81
  have u84 : ¬ P 103 := fun opp => c3717 arg0 opp u32
  have u85 : ¬ P 52 := fun opp => c3166 opp u48 u49 u51 u56 u58 u59 u60 u61 u83 u82 arg3 arg4 arg7
  have u86 : ¬ P 48 := fun opp => c3152 opp arg1 u84 u47 arg2 u42 u63 u64 u65 u66 u41 u52 u53 u54 u55 u44 arg7
  exact c61 u67 u69 u73 u74 u68 u70 u77 u78 u39 u62 u79 u80 u40 u86 u71 u72 u43 u85 u75 u76

private theorem r3776 (P : Nat → Prop)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c3426 : C3426 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c2839 : C2839 P)
    (c2838 : C2838 P)
    (c2500 : C2500 P)
    (c2499 : C2499 P)
    (c1152 : C1152 P)
    (c1150 : C1150 P)
    (c3772 : C3772 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c3556 : C3556 P)
    (c3698 : C3698 P)
    (c3172 : C3172 P)
    (c61 : C61 P)
    : C3776 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8 := fun opp => c3771 opp arg1 arg2 arg3
  have u1 : ¬ P 7 := fun opp => c15 opp u0
  have u2 : ¬ P 2 := fun opp => c3105 opp arg3
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 181 := fun opp => c3426 arg2 opp
  have u10 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u11 : P 13 := Classical.byContradiction fun opp => c22 u10 opp
  have u12 : P 14 := Classical.byContradiction fun opp => c28 u11 opp
  have u13 : ¬ P 314 := fun opp => c3261 opp u11 u12
  have u14 : ¬ P 312 := fun opp => c3436 opp u12
  have u15 : ¬ P 298 := fun opp => c3251 opp u11 u12
  have u16 : ¬ P 310 := fun opp => c3259 opp u11 u12
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u10 opp
  have u18 : ¬ P 297 := fun opp => c1295 arg2 opp u17
  have u19 : ¬ P 306 := fun opp => c3257 opp u11 u12
  have u20 : ¬ P 305 := fun opp => c1294 arg2 opp u12
  have u21 : ¬ P 304 := fun opp => c3256 opp u11 u12
  have u22 : ¬ P 308 := fun opp => c3258 opp u11 u12
  have u23 : ¬ P 299 := fun opp => c3252 opp u11 u12
  have u24 : ¬ P 296 := fun opp => c3250 opp u11 u12
  have u25 : ¬ P 295 := fun opp => c3249 opp u11 u12
  have u26 : ¬ P 300 := fun opp => c3253 opp u11 u12
  have u27 : ¬ P 303 := fun opp => c3447 opp u12
  have u28 : ¬ P 309 := fun opp => c3424 arg2 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u11 u12
  have u30 : ¬ P 301 := fun opp => c3184 opp arg2 arg3
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u16 u15 u14 u13
  have u32 : ¬ P 4 := fun opp => c3064 u31 opp
  have u33 : ¬ P 5 := fun opp => c3162 opp u32 u9 arg3
  have u34 : P 16 := Classical.byContradiction fun opp => c27 u11 opp
  have u35 : ¬ P 345 := fun opp => c3740 opp arg1 u34 u33
  have u36 : P 237 := Classical.byContradiction fun opp => c3180 arg1 opp arg3
  have u37 : ¬ P 349 := fun opp => c3642 opp u1 arg1
  have u38 : P 353 := Classical.byContradiction fun opp => c3144 u36 u35 opp u37 u4
  have u39 : ¬ P 43 := fun opp => c2839 u38 opp u8 u3 u1
  have u40 : ¬ P 47 := fun opp => c2838 u38 opp u8 u32 u1
  have u41 : ¬ P 63 := fun opp => c2500 u38 opp u3 u1
  have u42 : ¬ P 67 := fun opp => c2499 u38 opp u32 u1
  have u43 : ¬ P 51 := fun opp => c1152 u38 opp u1
  have u44 : ¬ P 71 := fun opp => c1150 u38 opp u1
  have u45 : ¬ P 44 := fun opp => c3772 opp arg2 arg3
  have u46 : ¬ P 0 := fun opp => c1 opp u3
  have u47 : ¬ P 35 := fun opp => c2393 opp u46 u32
  have u48 : ¬ P 39 := fun opp => c2385 opp u46 u32
  have u49 : ¬ P 36 := fun opp => c2391 opp u3 u32
  have u50 : ¬ P 40 := fun opp => c2383 opp u3 u32
  have u51 : ¬ P 49 := fun opp => c2362 opp arg3 u46
  have u52 : ¬ P 50 := fun opp => c2359 opp arg3 u46
  have u53 : ¬ P 37 := fun opp => c2388 opp arg3 u3
  have u54 : ¬ P 38 := fun opp => c2386 opp arg3 u3
  have u55 : ¬ P 53 := fun opp => c2353 opp arg3 u3
  have u56 : ¬ P 54 := fun opp => c2351 opp arg3 u3
  have u57 : ¬ P 41 := fun opp => c2380 opp u4 u3
  have u58 : ¬ P 42 := fun opp => c2378 opp u4 u3
  have u59 : ¬ P 45 := fun opp => c2371 opp u4 u3
  have u60 : ¬ P 46 := fun opp => c2368 opp u4 u3
  have u61 : ¬ P 64 := fun opp => c3556 arg0 opp
  have u62 : ¬ P 48 := fun opp => c3698 arg0 u36 opp
  have u63 : ¬ P 52 := fun opp => c3172 opp u61 u42 u41 u44 u33 arg3
  exact c61 u47 u49 u53 u54 u48 u50 u57 u58 u39 u45 u59 u60 u40 u62 u51 u52 u43 u63 u55 u56

private theorem r3777 (P : Nat → Prop)
    (c1513 : C1513 P)
    (c2572 : C2572 P)
    : C3777 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 9 := fun opp => c1513 arg1 arg0 opp
  exact c2572 arg2 arg0 arg3 u0

private theorem r3778 (P : Nat → Prop)
    (c899 : C899 P)
    (c3150 : C3150 P)
    : C3778 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 429 := fun opp => c899 opp arg0 arg3
  exact c3150 arg0 arg2 arg1 u0 arg3

private theorem r3779 (P : Nat → Prop)
    (c51 : C51 P)
    (c3352 : C3352 P)
    (c3308 : C3308 P)
    (c3309 : C3309 P)
    (c3311 : C3311 P)
    (c3312 : C3312 P)
    (c3313 : C3313 P)
    (c3314 : C3314 P)
    (c3315 : C3315 P)
    (c3316 : C3316 P)
    (c3317 : C3317 P)
    (c3318 : C3318 P)
    (c3320 : C3320 P)
    (c3307 : C3307 P)
    (c3310 : C3310 P)
    (c725 : C725 P)
    (c3366 : C3366 P)
    (c3306 : C3306 P)
    : C3779 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 27 := Classical.byContradiction fun opp => c51 arg4 opp
  have u1 : ¬ P 432 := fun opp => c3352 u0 opp
  have u2 : ¬ P 416 := fun opp => c3308 opp arg4 u0
  have u3 : ¬ P 418 := fun opp => c3309 opp arg4 u0
  have u4 : ¬ P 420 := fun opp => c3311 opp arg4 u0
  have u5 : ¬ P 422 := fun opp => c3312 opp arg4 u0
  have u6 : ¬ P 423 := fun opp => c3313 opp arg4 u0
  have u7 : ¬ P 424 := fun opp => c3314 opp arg4 u0
  have u8 : ¬ P 426 := fun opp => c3315 opp arg4 u0
  have u9 : ¬ P 428 := fun opp => c3316 opp arg4 u0
  have u10 : ¬ P 430 := fun opp => c3317 opp arg4 u0
  have u11 : ¬ P 431 := fun opp => c3318 opp arg4 u0
  have u12 : ¬ P 434 := fun opp => c3320 opp arg4 u0
  have u13 : ¬ P 415 := fun opp => c3307 opp arg4 u0
  have u14 : ¬ P 419 := fun opp => c3310 arg4 opp u0
  have u15 : ¬ P 429 := fun opp => c725 opp arg0
  have u16 : ¬ P 421 := fun opp => c3366 opp arg0
  exact c3306 u16 u15 u3 u12 u14 u4 u13 u2 u7 arg2 u8 arg3 u9 arg1 u10 u5 u1 u11 u6

private theorem r3780 (P : Nat → Prop)
    (c1349 : C1349 P)
    (c1107 : C1107 P)
    : C3780 P := by
  intro arg0 arg1 arg2
  have u0 : P 9 := Classical.byContradiction fun opp => c1349 arg2 arg0 opp
  exact c1107 arg1 arg0 u0

private theorem r3781 (P : Nat → Prop)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c46 : C46 P)
    (c1097 : C1097 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c43 : C43 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c3426 : C3426 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c747 : C747 P)
    (c560 : C560 P)
    (c575 : C575 P)
    (c578 : C578 P)
    (c569 : C569 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c566 : C566 P)
    (c1112 : C1112 P)
    (c581 : C581 P)
    (c3637 : C3637 P)
    (c1086 : C1086 P)
    (c572 : C572 P)
    (c584 : C584 P)
    (c3397 : C3397 P)
    (c947 : C947 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c35 : C35 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c916 : C916 P)
    (c3350 : C3350 P)
    (c3779 : C3779 P)
    (c557 : C557 P)
    (c3780 : C3780 P)
    (c3778 : C3778 P)
    (c3777 : C3777 P)
    (c3776 : C3776 P)
    (c1147 : C1147 P)
    (c13 : C13 P)
    (c1904 : C1904 P)
    (c1896 : C1896 P)
    (c1882 : C1882 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c1866 : C1866 P)
    (c1862 : C1862 P)
    (c1847 : C1847 P)
    (c1842 : C1842 P)
    (c3128 : C3128 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1817 : C1817 P)
    (c3773 : C3773 P)
    (c3775 : C3775 P)
    (c3774 : C3774 P)
    (c278 : C278 P)
    : C3781 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u1 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u2 : P 14 := Classical.byContradiction fun opp => c28 u1 opp
  have u3 : ¬ P 314 := fun opp => c3261 opp u1 u2
  have u4 : ¬ P 312 := fun opp => c3436 opp u2
  have u5 : ¬ P 298 := fun opp => c3251 opp u1 u2
  have u6 : ¬ P 310 := fun opp => c3259 opp u1 u2
  have u7 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u8 : ¬ P 297 := fun opp => c1295 arg3 opp u7
  have u9 : ¬ P 306 := fun opp => c3257 opp u1 u2
  have u10 : ¬ P 305 := fun opp => c1294 arg3 opp u2
  have u11 : ¬ P 304 := fun opp => c3256 opp u1 u2
  have u12 : ¬ P 308 := fun opp => c3258 opp u1 u2
  have u13 : ¬ P 299 := fun opp => c3252 opp u1 u2
  have u14 : ¬ P 296 := fun opp => c3250 opp u1 u2
  have u15 : ¬ P 295 := fun opp => c3249 opp u1 u2
  have u16 : ¬ P 300 := fun opp => c3253 opp u1 u2
  have u17 : ¬ P 303 := fun opp => c3447 opp u2
  have u18 : ¬ P 309 := fun opp => c3424 arg3 opp
  have u19 : ¬ P 302 := fun opp => c3254 opp u1 u2
  have u20 : ¬ P 301 := fun opp => c3184 opp arg3 arg4
  have u21 : P 313 := Classical.byContradiction fun opp => c3248 opp u20 u19 u18 u17 u16 u15 u14 u13 u12 u11 u10 u9 u8 u6 u5 u4 u3
  have u22 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u23 : P 21 := Classical.byContradiction fun opp => c41 u22 opp
  have u24 : P 23 := Classical.byContradiction fun opp => c42 u23 opp
  have u25 : P 26 := Classical.byContradiction fun opp => c45 u24 opp
  have u26 : P 27 := Classical.byContradiction fun opp => c51 u25 opp
  have u27 : P 24 := Classical.byContradiction fun opp => c46 u24 opp
  have u28 : ¬ P 367 := fun opp => c1097 opp u26 u27
  have u29 : P 30 := Classical.byContradiction fun opp => c50 u25 opp
  have u30 : P 31 := Classical.byContradiction fun opp => c57 u29 opp
  have u31 : P 22 := Classical.byContradiction fun opp => c43 u23 opp
  have u32 : ¬ P 358 := fun opp => c563 opp u22 u31 u27 u26 u30
  have u33 : ¬ P 374 := fun opp => c587 opp u22 u31 u27 u26 u30
  have u34 : ¬ P 181 := fun opp => c3426 arg3 opp
  have u35 : ¬ P 4 := fun opp => c3064 u21 opp
  have u36 : ¬ P 5 := fun opp => c3162 opp u35 u34 arg4
  have u37 : P 16 := Classical.byContradiction fun opp => c27 u1 opp
  have u38 : ¬ P 345 := fun opp => c3740 opp arg2 u37 u36
  have u39 : P 237 := Classical.byContradiction fun opp => c3180 arg2 opp arg4
  have u40 : ¬ P 8 := fun opp => c3771 opp arg2 arg3 arg4
  have u41 : ¬ P 7 := fun opp => c15 opp u40
  have u42 : ¬ P 349 := fun opp => c3642 opp u41 arg2
  have u43 : P 353 := Classical.byContradiction fun opp => c3144 u39 u38 opp u42 u22
  have u44 : ¬ P 373 := fun opp => c747 opp u43
  have u45 : ¬ P 356 := fun opp => c560 opp u22 u31 u27 u26 u30
  have u46 : ¬ P 366 := fun opp => c575 opp u22 u31 u27 u26 u30
  have u47 : ¬ P 368 := fun opp => c578 opp u22 u31 u27 u26 u30
  have u48 : ¬ P 362 := fun opp => c569 opp u22 u31 u27 u26 u30
  have u49 : ¬ P 355 := fun opp => c1139 opp u27 u31
  have u50 : ¬ P 359 := fun opp => c1128 opp u27 u31
  have u51 : ¬ P 360 := fun opp => c566 opp u22 u31 u27 u26 u30
  have u52 : ¬ P 363 := fun opp => c1112 opp u26 u31
  have u53 : ¬ P 370 := fun opp => c581 opp u22 u31 u27 u26 u30
  have u54 : ¬ P 357 := fun opp => c3637 opp arg3 u7
  have u55 : ¬ P 371 := fun opp => c1086 opp u26 u31
  have u56 : ¬ P 364 := fun opp => c572 opp u22 u31 u27 u26 u30
  have u57 : ¬ P 372 := fun opp => c584 opp u22 u31 u27 u26 u30
  have u58 : ¬ P 369 := fun opp => c3397 opp u43
  have u59 : ¬ P 417 := fun opp => c947 opp arg3 u7
  have u60 : ¬ P 294 := fun opp => c3247 opp u0 u7
  have u61 : ¬ P 288 := fun opp => c3243 opp u7 u0
  have u62 : ¬ P 286 := fun opp => c3242 opp u7 u0
  have u63 : ¬ P 284 := fun opp => c3241 opp u7 u0
  have u64 : ¬ P 293 := fun opp => c1342 u21 opp u30
  have u65 : ¬ P 283 := fun opp => c3469 opp u7
  have u66 : ¬ P 291 := fun opp => c3462 opp u7
  have u67 : ¬ P 292 := fun opp => c3461 opp u7
  have u68 : ¬ P 278 := fun opp => c3236 opp u7 u0
  have u69 : P 17 := Classical.byContradiction fun opp => c35 u37 opp
  have u70 : ¬ P 281 := fun opp => c1297 arg3 opp u69
  have u71 : ¬ P 282 := fun opp => c3239 opp u7 u0
  have u72 : ¬ P 276 := fun opp => c3235 opp u7 u0
  have u73 : ¬ P 275 := fun opp => c3234 opp u0 u7
  have u74 : ¬ P 280 := fun opp => c3238 opp u7 u0
  have u75 : ¬ P 279 := fun opp => c3237 opp u0 u7
  have u76 : ¬ P 285 := fun opp => c1296 arg3 opp u29
  have u77 : ¬ P 290 := fun opp => c3244 opp u7 u0
  have u78 : ¬ P 289 := fun opp => c3665 u21 opp u29
  have u79 : P 277 := Classical.byContradiction fun opp => c3233 u78 opp u77 u76 u75 u74 u73 u72 u71 u70 u68 u67 u66 u65 u64 u63 u62 u61 u60
  have u80 : ¬ P 425 := fun opp => c916 opp u79 u23
  have u81 : ¬ P 433 := fun opp => c3350 opp u39
  have u82 : ¬ P 361 := fun opp => c3779 opp u81 u80 u59 u25
  have u83 : P 365 := Classical.byContradiction fun opp => c557 u49 u45 u54 u32 u50 u51 u82 u48 u52 u56 opp u46 u28 u47 u58 u53 u55 u57 u44 u33
  have u84 : ¬ P 111 := fun opp => c3780 opp u83 u21
  have u85 : ¬ P 84 := fun opp => c3778 opp u81 u59 arg4
  have u86 : ¬ P 91 := fun opp => c3777 opp arg2 u21 u30
  have u87 : ¬ P 188 := fun opp => c3776 opp arg2 arg3 arg4
  have u88 : ¬ P 192 := fun opp => c1147 u43 opp u0
  have u89 : ¬ P 6 := fun opp => c13 opp u40
  have u90 : ¬ P 177 := fun opp => c1904 opp u69 u89
  have u91 : ¬ P 178 := fun opp => c1896 opp u69 u89
  have u92 : ¬ P 182 := fun opp => c1882 opp u26 u89
  have u93 : ¬ P 175 := fun opp => c1910 opp u35 u40
  have u94 : ¬ P 179 := fun opp => c1892 opp u35 u40
  have u95 : ¬ P 176 := fun opp => c1908 opp u89 u40
  have u96 : ¬ P 180 := fun opp => c1890 opp u89 u40
  have u97 : ¬ P 185 := fun opp => c1866 opp u69 u35
  have u98 : ¬ P 186 := fun opp => c1862 opp u69 u35
  have u99 : ¬ P 189 := fun opp => c1847 opp u69 u35
  have u100 : ¬ P 190 := fun opp => c1842 opp u69 u35
  have u101 : ¬ P 193 := fun opp => c3128 opp arg4
  have u102 : ¬ P 2 := fun opp => c3105 opp arg4
  have u103 : ¬ P 1 := fun opp => c3 opp u102
  have u104 : ¬ P 194 := fun opp => c1817 opp u22 u103
  have u105 : ¬ P 72 := fun opp => c3773 opp u84 arg0 arg1 arg2 arg3 arg4
  have u106 : ¬ P 187 := fun opp => c3775 opp u105 u84 u86 u85 arg2 arg3 arg4
  have u107 : ¬ P 183 := fun opp => c3774 opp u105 u84 u86 u85 arg2 arg3 arg4
  exact c278 u93 u95 u90 u91 u94 u96 u34 u92 u107 arg1 u97 u98 u106 u87 u99 u100 arg0 u88 u101 u104

private theorem r3782 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c947 : C947 P)
    (c3180 : C3180 P)
    (c3350 : C3350 P)
    (c3778 : C3778 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3777 : C3777 P)
    (c3771 : C3771 P)
    (c15 : C15 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c3426 : C3426 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c27 : C27 P)
    (c3740 : C3740 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c2839 : C2839 P)
    (c2838 : C2838 P)
    (c2500 : C2500 P)
    (c2499 : C2499 P)
    (c1152 : C1152 P)
    (c1150 : C1150 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2276 : C2276 P)
    (c2269 : C2269 P)
    (c43 : C43 P)
    (c2256 : C2256 P)
    (c2211 : C2211 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c3772 : C3772 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c1835 : C1835 P)
    (c2708 : C2708 P)
    (c3166 : C3166 P)
    (c3167 : C3167 P)
    (c3170 : C3170 P)
    (c61 : C61 P)
    : C3782 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : ¬ P 417 := fun opp => c947 opp arg2 u1
  have u3 : P 237 := Classical.byContradiction fun opp => c3180 arg1 opp arg3
  have u4 : ¬ P 433 := fun opp => c3350 opp u3
  have u5 : ¬ P 84 := fun opp => c3778 opp u4 u2 arg3
  have u6 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u7 : P 21 := Classical.byContradiction fun opp => c41 u6 opp
  have u8 : P 23 := Classical.byContradiction fun opp => c42 u7 opp
  have u9 : P 26 := Classical.byContradiction fun opp => c45 u8 opp
  have u10 : P 30 := Classical.byContradiction fun opp => c50 u9 opp
  have u11 : P 31 := Classical.byContradiction fun opp => c57 u10 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u13 : P 14 := Classical.byContradiction fun opp => c28 u12 opp
  have u14 : ¬ P 314 := fun opp => c3261 opp u12 u13
  have u15 : ¬ P 312 := fun opp => c3436 opp u13
  have u16 : ¬ P 298 := fun opp => c3251 opp u12 u13
  have u17 : ¬ P 310 := fun opp => c3259 opp u12 u13
  have u18 : ¬ P 297 := fun opp => c1295 arg2 opp u1
  have u19 : ¬ P 306 := fun opp => c3257 opp u12 u13
  have u20 : ¬ P 305 := fun opp => c1294 arg2 opp u13
  have u21 : ¬ P 304 := fun opp => c3256 opp u12 u13
  have u22 : ¬ P 308 := fun opp => c3258 opp u12 u13
  have u23 : ¬ P 299 := fun opp => c3252 opp u12 u13
  have u24 : ¬ P 296 := fun opp => c3250 opp u12 u13
  have u25 : ¬ P 295 := fun opp => c3249 opp u12 u13
  have u26 : ¬ P 300 := fun opp => c3253 opp u12 u13
  have u27 : ¬ P 303 := fun opp => c3447 opp u13
  have u28 : ¬ P 309 := fun opp => c3424 arg2 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u12 u13
  have u30 : ¬ P 301 := fun opp => c3184 opp arg2 arg3
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u17 u16 u15 u14
  have u32 : ¬ P 91 := fun opp => c3777 opp arg1 u31 u11
  have u33 : ¬ P 8 := fun opp => c3771 opp arg1 arg2 arg3
  have u34 : ¬ P 7 := fun opp => c15 opp u33
  have u35 : ¬ P 2 := fun opp => c3105 opp arg3
  have u36 : ¬ P 1 := fun opp => c3 opp u35
  have u37 : ¬ P 181 := fun opp => c3426 arg2 opp
  have u38 : ¬ P 4 := fun opp => c3064 u31 opp
  have u39 : ¬ P 5 := fun opp => c3162 opp u38 u37 arg3
  have u40 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u41 : ¬ P 345 := fun opp => c3740 opp arg1 u40 u39
  have u42 : ¬ P 349 := fun opp => c3642 opp u34 arg1
  have u43 : P 353 := Classical.byContradiction fun opp => c3144 u3 u41 opp u42 u6
  have u44 : ¬ P 43 := fun opp => c2839 u43 opp u10 u36 u34
  have u45 : ¬ P 47 := fun opp => c2838 u43 opp u10 u38 u34
  have u46 : ¬ P 63 := fun opp => c2500 u43 opp u36 u34
  have u47 : ¬ P 67 := fun opp => c2499 u43 opp u38 u34
  have u48 : ¬ P 51 := fun opp => c1152 u43 opp u34
  have u49 : ¬ P 71 := fun opp => c1150 u43 opp u34
  have u50 : ¬ P 6 := fun opp => c13 opp u33
  have u51 : ¬ P 3 := fun opp => c6 opp u50
  have u52 : ¬ P 77 := fun opp => c2276 opp u1 u51
  have u53 : ¬ P 78 := fun opp => c2269 opp u1 u51
  have u54 : P 22 := Classical.byContradiction fun opp => c43 u7 opp
  have u55 : ¬ P 82 := fun opp => c2256 opp u54 u51
  have u56 : ¬ P 93 := fun opp => c2211 opp u54 u50
  have u57 : ¬ P 0 := fun opp => c1 opp u36
  have u58 : ¬ P 75 := fun opp => c2281 opp u57 u50
  have u59 : ¬ P 79 := fun opp => c2265 opp u57 u50
  have u60 : ¬ P 76 := fun opp => c2279 opp u51 u50
  have u61 : ¬ P 80 := fun opp => c2263 opp u51 u50
  have u62 : ¬ P 44 := fun opp => c3772 opp arg2 arg3
  have u63 : ¬ P 35 := fun opp => c2393 opp u57 u38
  have u64 : ¬ P 39 := fun opp => c2385 opp u57 u38
  have u65 : ¬ P 36 := fun opp => c2391 opp u36 u38
  have u66 : ¬ P 40 := fun opp => c2383 opp u36 u38
  have u67 : ¬ P 49 := fun opp => c2362 opp arg3 u57
  have u68 : ¬ P 50 := fun opp => c2359 opp arg3 u57
  have u69 : ¬ P 37 := fun opp => c2388 opp arg3 u36
  have u70 : ¬ P 38 := fun opp => c2386 opp arg3 u36
  have u71 : ¬ P 53 := fun opp => c2353 opp arg3 u36
  have u72 : ¬ P 54 := fun opp => c2351 opp arg3 u36
  have u73 : ¬ P 41 := fun opp => c2380 opp u6 u36
  have u74 : ¬ P 42 := fun opp => c2378 opp u6 u36
  have u75 : ¬ P 45 := fun opp => c2371 opp u6 u36
  have u76 : ¬ P 46 := fun opp => c2368 opp u6 u36
  have u77 : ¬ P 83 := fun opp => c1835 arg0 opp u33
  have u78 : ¬ P 87 := fun opp => c2708 arg0 opp u11 u50
  have u79 : ¬ P 52 := fun opp => c3166 opp u52 u53 u55 u56 u58 u59 u60 u61 u78 u77 u32 u5 arg3
  have u80 : ¬ P 64 := fun opp => c3167 u3 u52 u53 u55 u56 u58 u59 u60 u61 u78 u77 u32 opp u48 u34 u62 u45 u63 u64 u65 u66 arg3
  have u81 : ¬ P 48 := fun opp => c3170 opp u5 u52 u53 u55 u56 u58 u59 u60 u61 u80 u78 u77 u32 u47 u46 u49 u39 arg3
  exact c61 u63 u65 u69 u70 u64 u66 u73 u74 u44 u62 u75 u76 u45 u81 u67 u68 u48 u79 u71 u72

private theorem r3783 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c916 : C916 P)
    (c3426 : C3426 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c3637 : C3637 P)
    (c947 : C947 P)
    (c43 : C43 P)
    (c46 : C46 P)
    (c51 : C51 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c584 : C584 P)
    (c581 : C581 P)
    (c578 : C578 P)
    (c575 : C575 P)
    (c572 : C572 P)
    (c569 : C569 P)
    (c566 : C566 P)
    (c560 : C560 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c1097 : C1097 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c3740 : C3740 P)
    (c3180 : C3180 P)
    (c3771 : C3771 P)
    (c3350 : C3350 P)
    (c15 : C15 P)
    (c3642 : C3642 P)
    (c3144 : C3144 P)
    (c747 : C747 P)
    (c3397 : C3397 P)
    (c3779 : C3779 P)
    (c557 : C557 P)
    (c3782 : C3782 P)
    (c1106 : C1106 P)
    (c3781 : C3781 P)
    : C3783 P := by
  intro arg0 arg1 arg2
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u3 : P 12 := Classical.byContradiction fun opp => c23 u2 opp
  have u4 : ¬ P 294 := fun opp => c3247 opp u2 u3
  have u5 : ¬ P 288 := fun opp => c3243 opp u3 u2
  have u6 : ¬ P 286 := fun opp => c3242 opp u3 u2
  have u7 : ¬ P 284 := fun opp => c3241 opp u3 u2
  have u8 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u9 : P 26 := Classical.byContradiction fun opp => c45 u8 opp
  have u10 : P 30 := Classical.byContradiction fun opp => c50 u9 opp
  have u11 : P 31 := Classical.byContradiction fun opp => c57 u10 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u2 opp
  have u13 : P 14 := Classical.byContradiction fun opp => c28 u12 opp
  have u14 : ¬ P 314 := fun opp => c3261 opp u12 u13
  have u15 : ¬ P 312 := fun opp => c3436 opp u13
  have u16 : ¬ P 298 := fun opp => c3251 opp u12 u13
  have u17 : ¬ P 310 := fun opp => c3259 opp u12 u13
  have u18 : ¬ P 297 := fun opp => c1295 arg1 opp u3
  have u19 : ¬ P 306 := fun opp => c3257 opp u12 u13
  have u20 : ¬ P 305 := fun opp => c1294 arg1 opp u13
  have u21 : ¬ P 304 := fun opp => c3256 opp u12 u13
  have u22 : ¬ P 308 := fun opp => c3258 opp u12 u13
  have u23 : ¬ P 299 := fun opp => c3252 opp u12 u13
  have u24 : ¬ P 296 := fun opp => c3250 opp u12 u13
  have u25 : ¬ P 295 := fun opp => c3249 opp u12 u13
  have u26 : ¬ P 300 := fun opp => c3253 opp u12 u13
  have u27 : ¬ P 303 := fun opp => c3447 opp u13
  have u28 : ¬ P 309 := fun opp => c3424 arg1 opp
  have u29 : ¬ P 302 := fun opp => c3254 opp u12 u13
  have u30 : ¬ P 301 := fun opp => c3184 opp arg1 arg2
  have u31 : P 313 := Classical.byContradiction fun opp => c3248 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u17 u16 u15 u14
  have u32 : ¬ P 293 := fun opp => c1342 u31 opp u11
  have u33 : ¬ P 283 := fun opp => c3469 opp u3
  have u34 : ¬ P 291 := fun opp => c3462 opp u3
  have u35 : ¬ P 292 := fun opp => c3461 opp u3
  have u36 : ¬ P 278 := fun opp => c3236 opp u3 u2
  have u37 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u38 : P 17 := Classical.byContradiction fun opp => c35 u37 opp
  have u39 : ¬ P 281 := fun opp => c1297 arg1 opp u38
  have u40 : ¬ P 282 := fun opp => c3239 opp u3 u2
  have u41 : ¬ P 276 := fun opp => c3235 opp u3 u2
  have u42 : ¬ P 275 := fun opp => c3234 opp u2 u3
  have u43 : ¬ P 280 := fun opp => c3238 opp u3 u2
  have u44 : ¬ P 279 := fun opp => c3237 opp u2 u3
  have u45 : ¬ P 285 := fun opp => c1296 arg1 opp u10
  have u46 : ¬ P 290 := fun opp => c3244 opp u3 u2
  have u47 : ¬ P 289 := fun opp => c3665 u31 opp u10
  have u48 : P 277 := Classical.byContradiction fun opp => c3233 u47 opp u46 u45 u44 u43 u42 u41 u40 u39 u36 u35 u34 u33 u32 u7 u6 u5 u4
  have u49 : ¬ P 425 := fun opp => c916 opp u48 u1
  have u50 : ¬ P 181 := fun opp => c3426 arg1 opp
  have u51 : ¬ P 4 := fun opp => c3064 u31 opp
  have u52 : ¬ P 5 := fun opp => c3162 opp u51 u50 arg2
  have u53 : ¬ P 357 := fun opp => c3637 opp arg1 u3
  have u54 : ¬ P 417 := fun opp => c947 opp arg1 u3
  have u55 : P 22 := Classical.byContradiction fun opp => c43 u1 opp
  have u56 : P 24 := Classical.byContradiction fun opp => c46 u8 opp
  have u57 : P 27 := Classical.byContradiction fun opp => c51 u9 opp
  have u58 : ¬ P 358 := fun opp => c563 opp u0 u55 u56 u57 u11
  have u59 : ¬ P 374 := fun opp => c587 opp u0 u55 u56 u57 u11
  have u60 : ¬ P 372 := fun opp => c584 opp u0 u55 u56 u57 u11
  have u61 : ¬ P 370 := fun opp => c581 opp u0 u55 u56 u57 u11
  have u62 : ¬ P 368 := fun opp => c578 opp u0 u55 u56 u57 u11
  have u63 : ¬ P 366 := fun opp => c575 opp u0 u55 u56 u57 u11
  have u64 : ¬ P 364 := fun opp => c572 opp u0 u55 u56 u57 u11
  have u65 : ¬ P 362 := fun opp => c569 opp u0 u55 u56 u57 u11
  have u66 : ¬ P 360 := fun opp => c566 opp u0 u55 u56 u57 u11
  have u67 : ¬ P 356 := fun opp => c560 opp u0 u55 u56 u57 u11
  have u68 : ¬ P 363 := fun opp => c1112 opp u57 u55
  have u69 : ¬ P 371 := fun opp => c1086 opp u57 u55
  have u70 : ¬ P 367 := fun opp => c1097 opp u57 u56
  have u71 : ¬ P 355 := fun opp => c1139 opp u56 u55
  have u72 : ¬ P 359 := fun opp => c1128 opp u56 u55
  have u73 : ¬ P 345 := fun opp => c3740 opp arg0 u37 u52
  have u74 : P 237 := Classical.byContradiction fun opp => c3180 arg0 opp arg2
  have u75 : ¬ P 8 := fun opp => c3771 opp arg0 arg1 arg2
  have u76 : ¬ P 433 := fun opp => c3350 opp u74
  have u77 : ¬ P 7 := fun opp => c15 opp u75
  have u78 : ¬ P 349 := fun opp => c3642 opp u77 arg0
  have u79 : P 353 := Classical.byContradiction fun opp => c3144 u74 u73 opp u78 u0
  have u80 : ¬ P 373 := fun opp => c747 opp u79
  have u81 : ¬ P 369 := fun opp => c3397 opp u79
  have u82 : ¬ P 361 := fun opp => c3779 opp u76 u49 u54 u9
  have u83 : P 365 := Classical.byContradiction fun opp => c557 u71 u67 u53 u58 u72 u66 u82 u65 u68 u64 opp u63 u70 u62 u81 u61 u69 u60 u80 u59
  have u84 : ¬ P 191 := fun opp => c3782 opp arg0 arg1 arg2
  have u85 : ¬ P 184 := fun opp => c1106 u83 opp arg2
  exact c3781 u84 u85 arg0 arg1 arg2

private theorem r3784 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3660 : C3660 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c28 : C28 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c417 : C417 P)
    (c1542 : C1542 P)
    (c1505 : C1505 P)
    (c432 : C432 P)
    (c3424 : C3424 P)
    (c1294 : C1294 P)
    (c1295 : C1295 P)
    (c3181 : C3181 P)
    (c423 : C423 P)
    (c1519 : C1519 P)
    (c408 : C408 P)
    (c1503 : C1503 P)
    (c414 : C414 P)
    (c420 : C420 P)
    (c405 : C405 P)
    (c1565 : C1565 P)
    (c411 : C411 P)
    (c426 : C426 P)
    (c3425 : C3425 P)
    (c1531 : C1531 P)
    (c3783 : C3783 P)
    (c402 : C402 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c3257 : C3257 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c760 : C760 P)
    (c1202 : C1202 P)
    (c3163 : C3163 P)
    (c1497 : C1497 P)
    (c3064 : C3064 P)
    (c2604 : C2604 P)
    (c947 : C947 P)
    (c3350 : C3350 P)
    (c3778 : C3778 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2276 : C2276 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c43 : C43 P)
    (c2211 : C2211 P)
    (c2256 : C2256 P)
    (c2605 : C2605 P)
    (c2269 : C2269 P)
    (c3166 : C3166 P)
    (c15 : C15 P)
    (c2606 : C2606 P)
    (c2607 : C2607 P)
    (c1500 : C1500 P)
    (c1499 : C1499 P)
    (c3772 : C3772 P)
    (c3426 : C3426 P)
    (c3162 : C3162 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c768 : C768 P)
    (c3637 : C3637 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c2838 : C2838 P)
    (c2839 : C2839 P)
    (c3168 : C3168 P)
    (c61 : C61 P)
    (c3170 : C3170 P)
    : C3784 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : ¬ P 257 := fun opp => c3660 arg2 opp u1
  have u3 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u4 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u5 : P 17 := Classical.byContradiction fun opp => c35 u4 opp
  have u6 : P 14 := Classical.byContradiction fun opp => c28 u3 opp
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u9 opp
  have u11 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u12 : P 31 := Classical.byContradiction fun opp => c57 u11 opp
  have u13 : ¬ P 264 := fun opp => c417 opp arg3 u1 u6 u5 u12
  have u14 : ¬ P 259 := fun opp => c1542 opp u6 u1
  have u15 : ¬ P 271 := fun opp => c1505 opp u5 u1
  have u16 : ¬ P 274 := fun opp => c432 opp arg3 u1 u6 u5 u12
  have u17 : ¬ P 309 := fun opp => c3424 arg2 opp
  have u18 : ¬ P 305 := fun opp => c1294 arg2 opp u6
  have u19 : ¬ P 297 := fun opp => c1295 arg2 opp u1
  have u20 : ¬ P 265 := fun opp => c3181 opp u19 u18 u17 u3
  have u21 : ¬ P 268 := fun opp => c423 opp arg3 u1 u6 u5 u12
  have u22 : ¬ P 267 := fun opp => c1519 opp u5 u6
  have u23 : ¬ P 258 := fun opp => c408 opp arg3 u1 u6 u5 u12
  have u24 : ¬ P 272 := fun opp => c1503 opp u12 u1
  have u25 : ¬ P 262 := fun opp => c414 opp arg3 u1 u6 u5 u12
  have u26 : ¬ P 266 := fun opp => c420 opp arg3 u1 u6 u5 u12
  have u27 : ¬ P 256 := fun opp => c405 opp arg3 u1 u6 u5 u12
  have u28 : ¬ P 255 := fun opp => c1565 opp u6 u1
  have u29 : ¬ P 260 := fun opp => c411 opp arg3 u1 u6 u5 u12
  have u30 : ¬ P 270 := fun opp => c426 opp arg3 u1 u6 u5 u12
  have u31 : ¬ P 261 := fun opp => c3425 arg2 opp
  have u32 : ¬ P 263 := fun opp => c1531 opp u5 u1
  have u33 : ¬ P 269 := fun opp => c3783 opp arg2 arg3
  have u34 : P 273 := Classical.byContradiction fun opp => c402 u28 u27 u2 u23 u14 u29 u31 u25 u32 u13 u20 u26 u22 u21 u33 u30 u15 u24 opp u16
  have u35 : ¬ P 314 := fun opp => c3261 opp u3 u6
  have u36 : ¬ P 312 := fun opp => c3436 opp u6
  have u37 : ¬ P 298 := fun opp => c3251 opp u3 u6
  have u38 : ¬ P 310 := fun opp => c3259 opp u3 u6
  have u39 : ¬ P 306 := fun opp => c3257 opp u3 u6
  have u40 : ¬ P 304 := fun opp => c3256 opp u3 u6
  have u41 : ¬ P 308 := fun opp => c3258 opp u3 u6
  have u42 : ¬ P 299 := fun opp => c3252 opp u3 u6
  have u43 : ¬ P 296 := fun opp => c3250 opp u3 u6
  have u44 : ¬ P 295 := fun opp => c3249 opp u3 u6
  have u45 : ¬ P 300 := fun opp => c3253 opp u3 u6
  have u46 : ¬ P 303 := fun opp => c3447 opp u6
  have u47 : ¬ P 302 := fun opp => c3254 opp u3 u6
  have u48 : ¬ P 301 := fun opp => c3184 opp arg2 arg3
  have u49 : P 313 := Classical.byContradiction fun opp => c3248 opp u48 u47 u17 u46 u45 u44 u43 u42 u41 u40 u18 u39 u19 u38 u37 u36 u35
  have u50 : ¬ P 337 := fun opp => c760 opp arg1
  have u51 : ¬ P 341 := fun opp => c1202 opp arg1 u7
  have u52 : ¬ P 8 := fun opp => c3163 opp u50 u51 u49 u34 u7
  have u53 : ¬ P 91 := fun opp => c1497 u34 opp u52
  have u54 : ¬ P 4 := fun opp => c3064 u49 opp
  have u55 : ¬ P 87 := fun opp => c2604 u34 opp u54 u52
  have u56 : ¬ P 417 := fun opp => c947 opp arg2 u1
  have u57 : ¬ P 433 := fun opp => c3350 opp arg1
  have u58 : ¬ P 84 := fun opp => c3778 opp u57 u56 arg3
  have u59 : ¬ P 6 := fun opp => c13 opp u52
  have u60 : ¬ P 3 := fun opp => c6 opp u59
  have u61 : ¬ P 77 := fun opp => c2276 opp u1 u60
  have u62 : ¬ P 80 := fun opp => c2263 opp u60 u59
  have u63 : ¬ P 76 := fun opp => c2279 opp u60 u59
  have u64 : ¬ P 2 := fun opp => c3105 opp arg3
  have u65 : ¬ P 1 := fun opp => c3 opp u64
  have u66 : ¬ P 0 := fun opp => c1 opp u65
  have u67 : ¬ P 79 := fun opp => c2265 opp u66 u59
  have u68 : ¬ P 75 := fun opp => c2281 opp u66 u59
  have u69 : P 22 := Classical.byContradiction fun opp => c43 u8 opp
  have u70 : ¬ P 93 := fun opp => c2211 opp u69 u59
  have u71 : ¬ P 82 := fun opp => c2256 opp u69 u60
  have u72 : ¬ P 83 := fun opp => c2605 u34 opp u65 u52
  have u73 : ¬ P 78 := fun opp => c2269 opp u1 u60
  have u74 : ¬ P 52 := fun opp => c3166 opp u61 u73 u71 u70 u68 u67 u63 u62 u55 u72 u53 u58 arg3
  have u75 : ¬ P 7 := fun opp => c15 opp u52
  have u76 : ¬ P 67 := fun opp => c2606 u34 opp u54 u75
  have u77 : ¬ P 63 := fun opp => c2607 u34 opp u65 u75
  have u78 : ¬ P 51 := fun opp => c1500 u34 opp u75
  have u79 : ¬ P 71 := fun opp => c1499 u34 opp u52
  have u80 : ¬ P 44 := fun opp => c3772 opp arg2 arg3
  have u81 : ¬ P 181 := fun opp => c3426 arg2 opp
  have u82 : ¬ P 5 := fun opp => c3162 opp u54 u81 arg3
  have u83 : ¬ P 35 := fun opp => c2393 opp u66 u54
  have u84 : ¬ P 39 := fun opp => c2385 opp u66 u54
  have u85 : ¬ P 36 := fun opp => c2391 opp u65 u54
  have u86 : ¬ P 40 := fun opp => c2383 opp u65 u54
  have u87 : ¬ P 294 := fun opp => c3247 opp u0 u1
  have u88 : ¬ P 288 := fun opp => c3243 opp u1 u0
  have u89 : ¬ P 286 := fun opp => c3242 opp u1 u0
  have u90 : ¬ P 284 := fun opp => c3241 opp u1 u0
  have u91 : ¬ P 293 := fun opp => c1342 u49 opp u12
  have u92 : ¬ P 283 := fun opp => c3469 opp u1
  have u93 : ¬ P 291 := fun opp => c3462 opp u1
  have u94 : ¬ P 292 := fun opp => c3461 opp u1
  have u95 : ¬ P 278 := fun opp => c3236 opp u1 u0
  have u96 : ¬ P 281 := fun opp => c1297 arg2 opp u5
  have u97 : ¬ P 282 := fun opp => c3239 opp u1 u0
  have u98 : ¬ P 276 := fun opp => c3235 opp u1 u0
  have u99 : ¬ P 275 := fun opp => c3234 opp u0 u1
  have u100 : ¬ P 280 := fun opp => c3238 opp u1 u0
  have u101 : ¬ P 279 := fun opp => c3237 opp u0 u1
  have u102 : ¬ P 285 := fun opp => c1296 arg2 opp u11
  have u103 : ¬ P 290 := fun opp => c3244 opp u1 u0
  have u104 : ¬ P 289 := fun opp => c3665 u49 opp u11
  have u105 : P 277 := Classical.byContradiction fun opp => c3233 u104 opp u103 u102 u101 u100 u99 u98 u97 u96 u95 u94 u93 u92 u91 u90 u89 u88 u87
  have u106 : ¬ P 245 := fun opp => c768 u49 opp
  have u107 : ¬ P 357 := fun opp => c3637 opp arg2 u1
  have u108 : ¬ P 49 := fun opp => c2362 opp arg3 u66
  have u109 : ¬ P 50 := fun opp => c2359 opp arg3 u66
  have u110 : ¬ P 37 := fun opp => c2388 opp arg3 u65
  have u111 : ¬ P 38 := fun opp => c2386 opp arg3 u65
  have u112 : ¬ P 53 := fun opp => c2353 opp arg3 u65
  have u113 : ¬ P 54 := fun opp => c2351 opp arg3 u65
  have u114 : ¬ P 41 := fun opp => c2380 opp u7 u65
  have u115 : ¬ P 42 := fun opp => c2378 opp u7 u65
  have u116 : ¬ P 45 := fun opp => c2371 opp u7 u65
  have u117 : ¬ P 46 := fun opp => c2368 opp u7 u65
  have u118 : ¬ P 47 := fun opp => c2838 arg0 opp u11 u54 u75
  have u119 : ¬ P 43 := fun opp => c2839 arg0 opp u11 u65 u75
  have u120 : ¬ P 64 := fun opp => c3168 u52 opp u75 u80 u118 u54 u106 u105 u34 u107 arg3
  have u121 : P 48 := Classical.byContradiction fun opp => c61 u83 u85 u110 u111 u84 u86 u114 u115 u119 u80 u116 u117 u118 opp u108 u109 u78 u74 u112 u113
  exact c3170 u121 u58 u61 u73 u71 u70 u68 u67 u63 u62 u120 u55 u72 u53 u76 u77 u79 u82 arg3

private theorem r3785 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3660 : C3660 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c28 : C28 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c417 : C417 P)
    (c1542 : C1542 P)
    (c1505 : C1505 P)
    (c432 : C432 P)
    (c3424 : C3424 P)
    (c1294 : C1294 P)
    (c1295 : C1295 P)
    (c3181 : C3181 P)
    (c423 : C423 P)
    (c1519 : C1519 P)
    (c408 : C408 P)
    (c1503 : C1503 P)
    (c414 : C414 P)
    (c420 : C420 P)
    (c405 : C405 P)
    (c1565 : C1565 P)
    (c411 : C411 P)
    (c426 : C426 P)
    (c3425 : C3425 P)
    (c1531 : C1531 P)
    (c3783 : C3783 P)
    (c402 : C402 P)
    (c3772 : C3772 P)
    (c3426 : C3426 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c3257 : C3257 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c768 : C768 P)
    (c3637 : C3637 P)
    (c947 : C947 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c43 : C43 P)
    (c760 : C760 P)
    (c3350 : C3350 P)
    (c1202 : C1202 P)
    (c3778 : C3778 P)
    (c3163 : C3163 P)
    (c13 : C13 P)
    (c15 : C15 P)
    (c1497 : C1497 P)
    (c1499 : C1499 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c1500 : C1500 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c3599 : C3599 P)
    (c3601 : C3601 P)
    (c3569 : C3569 P)
    (c3572 : C3572 P)
    (c3597 : C3597 P)
    (c3598 : C3598 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c2556 : C2556 P)
    (c3166 : C3166 P)
    (c3165 : C3165 P)
    (c3784 : C3784 P)
    (c3144 : C3144 P)
    (c2506 : C2506 P)
    (c2515 : C2515 P)
    (c2516 : C2516 P)
    (c2049 : C2049 P)
    (c2059 : C2059 P)
    (c2048 : C2048 P)
    (c2058 : C2058 P)
    (c3168 : C3168 P)
    (c61 : C61 P)
    (c3174 : C3174 P)
    (c1349 : C1349 P)
    : C3785 P := by
  intro arg0 arg1 arg2
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : ¬ P 257 := fun opp => c3660 arg1 opp u1
  have u3 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u4 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u5 : P 17 := Classical.byContradiction fun opp => c35 u4 opp
  have u6 : P 14 := Classical.byContradiction fun opp => c28 u3 opp
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u9 opp
  have u11 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u12 : P 31 := Classical.byContradiction fun opp => c57 u11 opp
  have u13 : ¬ P 264 := fun opp => c417 opp arg2 u1 u6 u5 u12
  have u14 : ¬ P 259 := fun opp => c1542 opp u6 u1
  have u15 : ¬ P 271 := fun opp => c1505 opp u5 u1
  have u16 : ¬ P 274 := fun opp => c432 opp arg2 u1 u6 u5 u12
  have u17 : ¬ P 309 := fun opp => c3424 arg1 opp
  have u18 : ¬ P 305 := fun opp => c1294 arg1 opp u6
  have u19 : ¬ P 297 := fun opp => c1295 arg1 opp u1
  have u20 : ¬ P 265 := fun opp => c3181 opp u19 u18 u17 u3
  have u21 : ¬ P 268 := fun opp => c423 opp arg2 u1 u6 u5 u12
  have u22 : ¬ P 267 := fun opp => c1519 opp u5 u6
  have u23 : ¬ P 258 := fun opp => c408 opp arg2 u1 u6 u5 u12
  have u24 : ¬ P 272 := fun opp => c1503 opp u12 u1
  have u25 : ¬ P 262 := fun opp => c414 opp arg2 u1 u6 u5 u12
  have u26 : ¬ P 266 := fun opp => c420 opp arg2 u1 u6 u5 u12
  have u27 : ¬ P 256 := fun opp => c405 opp arg2 u1 u6 u5 u12
  have u28 : ¬ P 255 := fun opp => c1565 opp u6 u1
  have u29 : ¬ P 260 := fun opp => c411 opp arg2 u1 u6 u5 u12
  have u30 : ¬ P 270 := fun opp => c426 opp arg2 u1 u6 u5 u12
  have u31 : ¬ P 261 := fun opp => c3425 arg1 opp
  have u32 : ¬ P 263 := fun opp => c1531 opp u5 u1
  have u33 : ¬ P 269 := fun opp => c3783 opp arg1 arg2
  have u34 : P 273 := Classical.byContradiction fun opp => c402 u28 u27 u2 u23 u14 u29 u31 u25 u32 u13 u20 u26 u22 u21 u33 u30 u15 u24 opp u16
  have u35 : ¬ P 44 := fun opp => c3772 opp arg1 arg2
  have u36 : ¬ P 181 := fun opp => c3426 arg1 opp
  have u37 : ¬ P 314 := fun opp => c3261 opp u3 u6
  have u38 : ¬ P 312 := fun opp => c3436 opp u6
  have u39 : ¬ P 298 := fun opp => c3251 opp u3 u6
  have u40 : ¬ P 310 := fun opp => c3259 opp u3 u6
  have u41 : ¬ P 306 := fun opp => c3257 opp u3 u6
  have u42 : ¬ P 304 := fun opp => c3256 opp u3 u6
  have u43 : ¬ P 308 := fun opp => c3258 opp u3 u6
  have u44 : ¬ P 299 := fun opp => c3252 opp u3 u6
  have u45 : ¬ P 296 := fun opp => c3250 opp u3 u6
  have u46 : ¬ P 295 := fun opp => c3249 opp u3 u6
  have u47 : ¬ P 300 := fun opp => c3253 opp u3 u6
  have u48 : ¬ P 303 := fun opp => c3447 opp u6
  have u49 : ¬ P 302 := fun opp => c3254 opp u3 u6
  have u50 : ¬ P 301 := fun opp => c3184 opp arg1 arg2
  have u51 : P 313 := Classical.byContradiction fun opp => c3248 opp u50 u49 u17 u48 u47 u46 u45 u44 u43 u42 u18 u41 u19 u40 u39 u38 u37
  have u52 : ¬ P 4 := fun opp => c3064 u51 opp
  have u53 : ¬ P 5 := fun opp => c3162 opp u52 u36 arg2
  have u54 : ¬ P 2 := fun opp => c3105 opp arg2
  have u55 : ¬ P 1 := fun opp => c3 opp u54
  have u56 : ¬ P 0 := fun opp => c1 opp u55
  have u57 : ¬ P 35 := fun opp => c2393 opp u56 u52
  have u58 : ¬ P 39 := fun opp => c2385 opp u56 u52
  have u59 : ¬ P 36 := fun opp => c2391 opp u55 u52
  have u60 : ¬ P 40 := fun opp => c2383 opp u55 u52
  have u61 : ¬ P 294 := fun opp => c3247 opp u0 u1
  have u62 : ¬ P 288 := fun opp => c3243 opp u1 u0
  have u63 : ¬ P 286 := fun opp => c3242 opp u1 u0
  have u64 : ¬ P 284 := fun opp => c3241 opp u1 u0
  have u65 : ¬ P 293 := fun opp => c1342 u51 opp u12
  have u66 : ¬ P 283 := fun opp => c3469 opp u1
  have u67 : ¬ P 291 := fun opp => c3462 opp u1
  have u68 : ¬ P 292 := fun opp => c3461 opp u1
  have u69 : ¬ P 278 := fun opp => c3236 opp u1 u0
  have u70 : ¬ P 281 := fun opp => c1297 arg1 opp u5
  have u71 : ¬ P 282 := fun opp => c3239 opp u1 u0
  have u72 : ¬ P 276 := fun opp => c3235 opp u1 u0
  have u73 : ¬ P 275 := fun opp => c3234 opp u0 u1
  have u74 : ¬ P 280 := fun opp => c3238 opp u1 u0
  have u75 : ¬ P 279 := fun opp => c3237 opp u0 u1
  have u76 : ¬ P 285 := fun opp => c1296 arg1 opp u11
  have u77 : ¬ P 290 := fun opp => c3244 opp u1 u0
  have u78 : ¬ P 289 := fun opp => c3665 u51 opp u11
  have u79 : P 277 := Classical.byContradiction fun opp => c3233 u78 opp u77 u76 u75 u74 u73 u72 u71 u70 u69 u68 u67 u66 u65 u64 u63 u62 u61
  have u80 : ¬ P 245 := fun opp => c768 u51 opp
  have u81 : ¬ P 357 := fun opp => c3637 opp arg1 u1
  have u82 : ¬ P 417 := fun opp => c947 opp arg1 u1
  have u83 : ¬ P 49 := fun opp => c2362 opp arg2 u56
  have u84 : ¬ P 50 := fun opp => c2359 opp arg2 u56
  have u85 : ¬ P 37 := fun opp => c2388 opp arg2 u55
  have u86 : ¬ P 38 := fun opp => c2386 opp arg2 u55
  have u87 : ¬ P 53 := fun opp => c2353 opp arg2 u55
  have u88 : ¬ P 54 := fun opp => c2351 opp arg2 u55
  have u89 : ¬ P 41 := fun opp => c2380 opp u7 u55
  have u90 : ¬ P 42 := fun opp => c2378 opp u7 u55
  have u91 : ¬ P 45 := fun opp => c2371 opp u7 u55
  have u92 : ¬ P 46 := fun opp => c2368 opp u7 u55
  have u93 : P 22 := Classical.byContradiction fun opp => c43 u8 opp
  have u94 : ¬ P 337 := fun opp => c760 opp arg0
  have u95 : ¬ P 433 := fun opp => c3350 opp arg0
  have u96 : ¬ P 341 := fun opp => c1202 opp arg0 u7
  have u97 : ¬ P 84 := fun opp => c3778 opp u95 u82 arg2
  have u98 : ¬ P 8 := fun opp => c3163 opp u94 u96 u51 u34 u7
  have u99 : ¬ P 6 := fun opp => c13 opp u98
  have u100 : ¬ P 7 := fun opp => c15 opp u98
  have u101 : ¬ P 91 := fun opp => c1497 u34 opp u98
  have u102 : ¬ P 71 := fun opp => c1499 u34 opp u98
  have u103 : ¬ P 83 := fun opp => c2605 u34 opp u55 u98
  have u104 : ¬ P 87 := fun opp => c2604 u34 opp u52 u98
  have u105 : ¬ P 3 := fun opp => c6 opp u99
  have u106 : ¬ P 80 := fun opp => c2263 opp u105 u99
  have u107 : ¬ P 76 := fun opp => c2279 opp u105 u99
  have u108 : ¬ P 79 := fun opp => c2265 opp u56 u99
  have u109 : ¬ P 75 := fun opp => c2281 opp u56 u99
  have u110 : ¬ P 93 := fun opp => c2211 opp u93 u99
  have u111 : ¬ P 51 := fun opp => c1500 u34 opp u100
  have u112 : ¬ P 63 := fun opp => c2607 u34 opp u55 u100
  have u113 : ¬ P 67 := fun opp => c2606 u34 opp u52 u100
  have u114 : ¬ P 138 := fun opp => c3599 opp u105
  have u115 : ¬ P 137 := fun opp => c3601 opp u105
  have u116 : ¬ P 154 := fun opp => c3569 opp u105
  have u117 : ¬ P 153 := fun opp => c3572 opp u105
  have u118 : ¬ P 142 := fun opp => c3597 opp u105
  have u119 : ¬ P 141 := fun opp => c3598 opp u105
  have u120 : ¬ P 82 := fun opp => c2256 opp u93 u105
  have u121 : ¬ P 78 := fun opp => c2269 opp u1 u105
  have u122 : ¬ P 77 := fun opp => c2276 opp u1 u105
  have u123 : ¬ P 107 := fun opp => c2556 arg1 opp u105 u98
  have u124 : ¬ P 52 := fun opp => c3166 opp u122 u121 u120 u110 u109 u108 u107 u106 u104 u103 u101 u97 arg2
  have u125 : ¬ P 345 := fun opp => c3165 opp arg0 u122 u121 u120 u110 u109 u108 u107 u106 u104 u103 u101 u97 arg2
  have u126 : ¬ P 353 := fun opp => c3784 opp arg0 arg1 arg2
  have u127 : P 349 := Classical.byContradiction fun opp => c3144 arg0 u125 u126 opp u7
  have u128 : ¬ P 9 := fun opp => c2506 u127 u51 u12 opp
  have u129 : ¬ P 47 := fun opp => c2515 u127 opp u52 u100
  have u130 : ¬ P 43 := fun opp => c2516 u127 opp u55 u100
  have u131 : ¬ P 139 := fun opp => c2049 opp u54 u128
  have u132 : ¬ P 135 := fun opp => c2059 opp u54 u128
  have u133 : ¬ P 140 := fun opp => c2048 opp u105 u128
  have u134 : ¬ P 136 := fun opp => c2058 opp u105 u128
  have u135 : ¬ P 64 := fun opp => c3168 u98 opp u100 u35 u129 u52 u80 u79 u34 u81 arg2
  have u136 : P 48 := Classical.byContradiction fun opp => c61 u57 u59 u85 u86 u58 u60 u89 u90 u130 u35 u91 u92 u129 opp u83 u84 u111 u124 u87 u88
  have u137 : P 111 := Classical.byContradiction fun opp => c3174 u136 opp u134 u133 u132 u131 u122 u121 u120 u119 u118 u117 u116 u115 u114 u110 u109 u108 u107 u106 u135 u104 u123 u103 u101 u113 u112 u102 u100 u53 arg2
  exact c1349 u51 u137 u128

private theorem r3786 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c947 : C947 P)
    (c3105 : C3105 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c3261 : C3261 P)
    (c3436 : C3436 P)
    (c3251 : C3251 P)
    (c3259 : C3259 P)
    (c1295 : C1295 P)
    (c3257 : C3257 P)
    (c1294 : C1294 P)
    (c3256 : C3256 P)
    (c3258 : C3258 P)
    (c3252 : C3252 P)
    (c3250 : C3250 P)
    (c3249 : C3249 P)
    (c3253 : C3253 P)
    (c3447 : C3447 P)
    (c3424 : C3424 P)
    (c3254 : C3254 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c1345 : C1345 P)
    (c27 : C27 P)
    (c1583 : C1583 P)
    (c1581 : C1581 P)
    (c3660 : C3660 P)
    (c35 : C35 P)
    (c417 : C417 P)
    (c1542 : C1542 P)
    (c1505 : C1505 P)
    (c432 : C432 P)
    (c3181 : C3181 P)
    (c423 : C423 P)
    (c1519 : C1519 P)
    (c408 : C408 P)
    (c1503 : C1503 P)
    (c414 : C414 P)
    (c420 : C420 P)
    (c405 : C405 P)
    (c1565 : C1565 P)
    (c411 : C411 P)
    (c426 : C426 P)
    (c3425 : C3425 P)
    (c1531 : C1531 P)
    (c3783 : C3783 P)
    (c402 : C402 P)
    (c776 : C776 P)
    (c768 : C768 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c1599 : C1599 P)
    (c395 : C395 P)
    (c1642 : C1642 P)
    (c386 : C386 P)
    (c1619 : C1619 P)
    (c374 : C374 P)
    (c1668 : C1668 P)
    (c380 : C380 P)
    (c401 : C401 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c3785 : C3785 P)
    (c371 : C371 P)
    (c875 : C875 P)
    (c3778 : C3778 P)
    (c3426 : C3426 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c2671 : C2671 P)
    (c1637 : C1637 P)
    (c3772 : C3772 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c3247 : C3247 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c1342 : C1342 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3236 : C3236 P)
    (c1297 : C1297 P)
    (c3239 : C3239 P)
    (c3235 : C3235 P)
    (c3234 : C3234 P)
    (c3238 : C3238 P)
    (c3237 : C3237 P)
    (c1296 : C1296 P)
    (c3244 : C3244 P)
    (c3665 : C3665 P)
    (c3233 : C3233 P)
    (c3666 : C3666 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c3637 : C3637 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c1671 : C1671 P)
    (c43 : C43 P)
    (c3504 : C3504 P)
    (c1498 : C1498 P)
    (c1500 : C1500 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c3169 : C3169 P)
    (c13 : C13 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c3168 : C3168 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c3172 : C3172 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c61 : C61 P)
    (c3170 : C3170 P)
    : C3786 P := by
  intro arg0 arg1 arg2
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : ¬ P 417 := fun opp => c947 opp arg1 u1
  have u3 : ¬ P 2 := fun opp => c3105 opp arg2
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : P 31 := Classical.byContradiction fun opp => c57 u8 opp
  have u10 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u11 : P 14 := Classical.byContradiction fun opp => c28 u10 opp
  have u12 : ¬ P 314 := fun opp => c3261 opp u10 u11
  have u13 : ¬ P 312 := fun opp => c3436 opp u11
  have u14 : ¬ P 298 := fun opp => c3251 opp u10 u11
  have u15 : ¬ P 310 := fun opp => c3259 opp u10 u11
  have u16 : ¬ P 297 := fun opp => c1295 arg1 opp u1
  have u17 : ¬ P 306 := fun opp => c3257 opp u10 u11
  have u18 : ¬ P 305 := fun opp => c1294 arg1 opp u11
  have u19 : ¬ P 304 := fun opp => c3256 opp u10 u11
  have u20 : ¬ P 308 := fun opp => c3258 opp u10 u11
  have u21 : ¬ P 299 := fun opp => c3252 opp u10 u11
  have u22 : ¬ P 296 := fun opp => c3250 opp u10 u11
  have u23 : ¬ P 295 := fun opp => c3249 opp u10 u11
  have u24 : ¬ P 300 := fun opp => c3253 opp u10 u11
  have u25 : ¬ P 303 := fun opp => c3447 opp u11
  have u26 : ¬ P 309 := fun opp => c3424 arg1 opp
  have u27 : ¬ P 302 := fun opp => c3254 opp u10 u11
  have u28 : ¬ P 301 := fun opp => c3184 opp arg1 arg2
  have u29 : P 313 := Classical.byContradiction fun opp => c3248 opp u28 u27 u26 u25 u24 u23 u22 u21 u20 u19 u18 u17 u16 u15 u14 u13 u12
  have u30 : ¬ P 249 := fun opp => c1345 u29 opp u9
  have u31 : P 16 := Classical.byContradiction fun opp => c27 u10 opp
  have u32 : ¬ P 251 := fun opp => c1583 opp u31 u0
  have u33 : ¬ P 252 := fun opp => c1581 opp u8 u0
  have u34 : ¬ P 257 := fun opp => c3660 arg1 opp u1
  have u35 : P 17 := Classical.byContradiction fun opp => c35 u31 opp
  have u36 : ¬ P 264 := fun opp => c417 opp arg2 u1 u11 u35 u9
  have u37 : ¬ P 259 := fun opp => c1542 opp u11 u1
  have u38 : ¬ P 271 := fun opp => c1505 opp u35 u1
  have u39 : ¬ P 274 := fun opp => c432 opp arg2 u1 u11 u35 u9
  have u40 : ¬ P 265 := fun opp => c3181 opp u16 u18 u26 u10
  have u41 : ¬ P 268 := fun opp => c423 opp arg2 u1 u11 u35 u9
  have u42 : ¬ P 267 := fun opp => c1519 opp u35 u11
  have u43 : ¬ P 258 := fun opp => c408 opp arg2 u1 u11 u35 u9
  have u44 : ¬ P 272 := fun opp => c1503 opp u9 u1
  have u45 : ¬ P 262 := fun opp => c414 opp arg2 u1 u11 u35 u9
  have u46 : ¬ P 266 := fun opp => c420 opp arg2 u1 u11 u35 u9
  have u47 : ¬ P 256 := fun opp => c405 opp arg2 u1 u11 u35 u9
  have u48 : ¬ P 255 := fun opp => c1565 opp u11 u1
  have u49 : ¬ P 260 := fun opp => c411 opp arg2 u1 u11 u35 u9
  have u50 : ¬ P 270 := fun opp => c426 opp arg2 u1 u11 u35 u9
  have u51 : ¬ P 261 := fun opp => c3425 arg1 opp
  have u52 : ¬ P 263 := fun opp => c1531 opp u35 u1
  have u53 : ¬ P 269 := fun opp => c3783 opp arg1 arg2
  have u54 : P 273 := Classical.byContradiction fun opp => c402 u48 u47 u34 u43 u37 u49 u51 u45 u52 u36 u40 u46 u42 u41 u53 u50 u38 u44 opp u39
  have u55 : ¬ P 253 := fun opp => c776 u54 opp
  have u56 : ¬ P 245 := fun opp => c768 u29 opp
  have u57 : ¬ P 238 := fun opp => c377 opp arg2 u0 u10 u31 u8
  have u58 : ¬ P 248 := fun opp => c392 opp arg2 u0 u10 u31 u8
  have u59 : ¬ P 247 := fun opp => c1599 opp u31 u10
  have u60 : ¬ P 250 := fun opp => c395 opp arg2 u0 u10 u31 u8
  have u61 : ¬ P 239 := fun opp => c1642 opp u10 u0
  have u62 : ¬ P 244 := fun opp => c386 opp arg2 u0 u10 u31 u8
  have u63 : ¬ P 243 := fun opp => c1619 opp u31 u0
  have u64 : ¬ P 236 := fun opp => c374 opp arg2 u0 u10 u31 u8
  have u65 : ¬ P 235 := fun opp => c1668 opp u10 u0
  have u66 : ¬ P 240 := fun opp => c380 opp arg2 u0 u10 u31 u8
  have u67 : ¬ P 254 := fun opp => c401 opp arg2 u0 u10 u31 u8
  have u68 : ¬ P 246 := fun opp => c389 opp arg2 u0 u10 u31 u8
  have u69 : ¬ P 242 := fun opp => c383 opp arg2 u0 u10 u31 u8
  have u70 : ¬ P 237 := fun opp => c3785 opp arg1 arg2
  have u71 : P 241 := Classical.byContradiction fun opp => c371 u65 u64 u70 u57 u61 u66 opp u69 u63 u62 u56 u68 u59 u58 u30 u60 u32 u33 u55 u67
  have u72 : ¬ P 433 := fun opp => c875 opp u71 u3
  have u73 : ¬ P 84 := fun opp => c3778 opp u72 u2 arg2
  have u74 : ¬ P 181 := fun opp => c3426 arg1 opp
  have u75 : ¬ P 4 := fun opp => c3064 u29 opp
  have u76 : ¬ P 5 := fun opp => c3162 opp u75 u74 arg2
  have u77 : ¬ P 47 := fun opp => c2671 u71 opp u3 u76
  have u78 : ¬ P 43 := fun opp => c1637 u71 opp u3
  have u79 : ¬ P 44 := fun opp => c3772 opp arg1 arg2
  have u80 : ¬ P 1 := fun opp => c3 opp u3
  have u81 : ¬ P 0 := fun opp => c1 opp u80
  have u82 : ¬ P 35 := fun opp => c2393 opp u81 u75
  have u83 : ¬ P 39 := fun opp => c2385 opp u81 u75
  have u84 : ¬ P 36 := fun opp => c2391 opp u80 u75
  have u85 : ¬ P 40 := fun opp => c2383 opp u80 u75
  have u86 : ¬ P 294 := fun opp => c3247 opp u0 u1
  have u87 : ¬ P 288 := fun opp => c3243 opp u1 u0
  have u88 : ¬ P 286 := fun opp => c3242 opp u1 u0
  have u89 : ¬ P 284 := fun opp => c3241 opp u1 u0
  have u90 : ¬ P 293 := fun opp => c1342 u29 opp u9
  have u91 : ¬ P 283 := fun opp => c3469 opp u1
  have u92 : ¬ P 291 := fun opp => c3462 opp u1
  have u93 : ¬ P 292 := fun opp => c3461 opp u1
  have u94 : ¬ P 278 := fun opp => c3236 opp u1 u0
  have u95 : ¬ P 281 := fun opp => c1297 arg1 opp u35
  have u96 : ¬ P 282 := fun opp => c3239 opp u1 u0
  have u97 : ¬ P 276 := fun opp => c3235 opp u1 u0
  have u98 : ¬ P 275 := fun opp => c3234 opp u0 u1
  have u99 : ¬ P 280 := fun opp => c3238 opp u1 u0
  have u100 : ¬ P 279 := fun opp => c3237 opp u0 u1
  have u101 : ¬ P 285 := fun opp => c1296 arg1 opp u8
  have u102 : ¬ P 290 := fun opp => c3244 opp u1 u0
  have u103 : ¬ P 289 := fun opp => c3665 u29 opp u8
  have u104 : P 277 := Classical.byContradiction fun opp => c3233 u103 opp u102 u101 u100 u99 u98 u97 u96 u95 u94 u93 u92 u91 u90 u89 u88 u87 u86
  have u105 : ¬ P 229 := fun opp => c3666 u29 opp u6
  have u106 : P 24 := Classical.byContradiction fun opp => c46 u6 opp
  have u107 : ¬ P 233 := fun opp => c1347 u29 opp u106
  have u108 : ¬ P 357 := fun opp => c3637 opp arg1 u1
  have u109 : ¬ P 49 := fun opp => c2362 opp arg2 u81
  have u110 : ¬ P 50 := fun opp => c2359 opp arg2 u81
  have u111 : ¬ P 37 := fun opp => c2388 opp arg2 u80
  have u112 : ¬ P 38 := fun opp => c2386 opp arg2 u80
  have u113 : ¬ P 53 := fun opp => c2353 opp arg2 u80
  have u114 : ¬ P 54 := fun opp => c2351 opp arg2 u80
  have u115 : ¬ P 41 := fun opp => c2380 opp u4 u80
  have u116 : ¬ P 42 := fun opp => c2378 opp u4 u80
  have u117 : ¬ P 45 := fun opp => c2371 opp u4 u80
  have u118 : ¬ P 46 := fun opp => c2368 opp u4 u80
  have u119 : ¬ P 234 := fun opp => c1671 opp u6 u3
  have u120 : P 22 := Classical.byContradiction fun opp => c43 u5 opp
  have u121 : ¬ P 225 := fun opp => c3504 opp arg0
  have u122 : ¬ P 71 := fun opp => c1498 u54 opp arg0
  have u123 : ¬ P 51 := fun opp => c1500 u54 opp arg0
  have u124 : ¬ P 63 := fun opp => c2607 u54 opp u80 arg0
  have u125 : ¬ P 67 := fun opp => c2606 u54 opp u75 arg0
  have u126 : ¬ P 8 := fun opp => c3169 opp arg0 u107 u105 u121 u119
  have u127 : ¬ P 6 := fun opp => c13 opp u126
  have u128 : ¬ P 91 := fun opp => c1497 u54 opp u126
  have u129 : ¬ P 83 := fun opp => c2605 u54 opp u80 u126
  have u130 : ¬ P 87 := fun opp => c2604 u54 opp u75 u126
  have u131 : ¬ P 64 := fun opp => c3168 u126 opp arg0 u79 u77 u75 u56 u104 u54 u108 arg2
  have u132 : ¬ P 3 := fun opp => c6 opp u127
  have u133 : ¬ P 80 := fun opp => c2263 opp u132 u127
  have u134 : ¬ P 76 := fun opp => c2279 opp u132 u127
  have u135 : ¬ P 79 := fun opp => c2265 opp u81 u127
  have u136 : ¬ P 75 := fun opp => c2281 opp u81 u127
  have u137 : ¬ P 93 := fun opp => c2211 opp u120 u127
  have u138 : ¬ P 52 := fun opp => c3172 opp u131 u125 u124 u122 u76 arg2
  have u139 : ¬ P 82 := fun opp => c2256 opp u120 u132
  have u140 : ¬ P 78 := fun opp => c2269 opp u1 u132
  have u141 : ¬ P 77 := fun opp => c2276 opp u1 u132
  have u142 : P 48 := Classical.byContradiction fun opp => c61 u82 u84 u111 u112 u83 u85 u115 u116 u78 u79 u117 u118 u77 opp u109 u110 u123 u138 u113 u114
  exact c3170 u142 u73 u141 u140 u139 u137 u136 u135 u134 u133 u131 u130 u129 u128 u125 u124 u122 u76 arg2

private theorem r3787 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c28 : C28 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c432 : C432 P)
    (c426 : C426 P)
    (c423 : C423 P)
    (c420 : C420 P)
    (c417 : C417 P)
    (c414 : C414 P)
    (c411 : C411 P)
    (c408 : C408 P)
    (c405 : C405 P)
    (c1503 : C1503 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c1531 : C1531 P)
    (c1505 : C1505 P)
    (c46 : C46 P)
    (c3378 : C3378 P)
    (c3373 : C3373 P)
    (c3372 : C3372 P)
    (c3447 : C3447 P)
    (c1519 : C1519 P)
    (c3436 : C3436 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c3295 : C3295 P)
    (c3292 : C3292 P)
    (c3302 : C3302 P)
    (c3301 : C3301 P)
    (c3300 : C3300 P)
    (c3299 : C3299 P)
    (c3297 : C3297 P)
    (c3296 : C3296 P)
    (c3294 : C3294 P)
    (c3293 : C3293 P)
    (c3305 : C3305 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c3244 : C3244 P)
    (c3243 : C3243 P)
    (c3242 : C3242 P)
    (c3241 : C3241 P)
    (c3239 : C3239 P)
    (c3238 : C3238 P)
    (c3236 : C3236 P)
    (c3235 : C3235 P)
    (c3469 : C3469 P)
    (c3462 : C3462 P)
    (c3461 : C3461 P)
    (c3261 : C3261 P)
    (c3257 : C3257 P)
    (c3259 : C3259 P)
    (c3254 : C3254 P)
    (c3253 : C3253 P)
    (c3250 : C3250 P)
    (c3258 : C3258 P)
    (c3256 : C3256 P)
    (c3251 : C3251 P)
    (c1599 : C1599 P)
    (c3252 : C3252 P)
    (c3249 : C3249 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c3247 : C3247 P)
    (c3237 : C3237 P)
    (c3234 : C3234 P)
    (c947 : C947 P)
    (c3424 : C3424 P)
    (c1294 : C1294 P)
    (c1295 : C1295 P)
    (c1296 : C1296 P)
    (c1297 : C1297 P)
    (c3425 : C3425 P)
    (c3637 : C3637 P)
    (c3660 : C3660 P)
    (c3181 : C3181 P)
    (c3184 : C3184 P)
    (c3248 : C3248 P)
    (c768 : C768 P)
    (c2970 : C2970 P)
    (c1342 : C1342 P)
    (c1345 : C1345 P)
    (c1347 : C1347 P)
    (c3665 : C3665 P)
    (c3666 : C3666 P)
    (c3233 : C3233 P)
    (c916 : C916 P)
    (c3783 : C3783 P)
    (c402 : C402 P)
    (c776 : C776 P)
    (c3785 : C3785 P)
    (c371 : C371 P)
    (c875 : C875 P)
    (c3779 : C3779 P)
    (c3786 : C3786 P)
    (c15 : C15 P)
    (c1300 : C1300 P)
    (c17 : C17 P)
    (c3107 : C3107 P)
    (c1299 : C1299 P)
    (c3139 : C3139 P)
    (c1077 : C1077 P)
    (c3138 : C3138 P)
    (c3624 : C3624 P)
    (c3045 : C3045 P)
    (c1000 : C1000 P)
    (c3291 : C3291 P)
    : C3787 P := by
  intro arg0 arg1
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : ¬ P 2 := fun opp => c3105 opp arg1
  have u4 : ¬ P 234 := fun opp => c1671 opp u2 u3
  have u5 : P 11 := Classical.byContradiction fun opp => c20 arg1 opp
  have u6 : P 13 := Classical.byContradiction fun opp => c22 u5 opp
  have u7 : P 16 := Classical.byContradiction fun opp => c27 u6 opp
  have u8 : P 17 := Classical.byContradiction fun opp => c35 u7 opp
  have u9 : P 12 := Classical.byContradiction fun opp => c23 u5 opp
  have u10 : P 14 := Classical.byContradiction fun opp => c28 u6 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u2 opp
  have u12 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c57 u12 opp
  have u14 : ¬ P 274 := fun opp => c432 opp arg1 u9 u10 u8 u13
  have u15 : ¬ P 270 := fun opp => c426 opp arg1 u9 u10 u8 u13
  have u16 : ¬ P 268 := fun opp => c423 opp arg1 u9 u10 u8 u13
  have u17 : ¬ P 266 := fun opp => c420 opp arg1 u9 u10 u8 u13
  have u18 : ¬ P 264 := fun opp => c417 opp arg1 u9 u10 u8 u13
  have u19 : ¬ P 262 := fun opp => c414 opp arg1 u9 u10 u8 u13
  have u20 : ¬ P 260 := fun opp => c411 opp arg1 u9 u10 u8 u13
  have u21 : ¬ P 258 := fun opp => c408 opp arg1 u9 u10 u8 u13
  have u22 : ¬ P 256 := fun opp => c405 opp arg1 u9 u10 u8 u13
  have u23 : ¬ P 272 := fun opp => c1503 opp u13 u9
  have u24 : ¬ P 250 := fun opp => c395 opp arg1 u5 u6 u7 u12
  have u25 : ¬ P 246 := fun opp => c389 opp arg1 u5 u6 u7 u12
  have u26 : ¬ P 242 := fun opp => c383 opp arg1 u5 u6 u7 u12
  have u27 : ¬ P 254 := fun opp => c401 opp arg1 u5 u6 u7 u12
  have u28 : ¬ P 238 := fun opp => c377 opp arg1 u5 u6 u7 u12
  have u29 : ¬ P 248 := fun opp => c392 opp arg1 u5 u6 u7 u12
  have u30 : ¬ P 244 := fun opp => c386 opp arg1 u5 u6 u7 u12
  have u31 : ¬ P 240 := fun opp => c380 opp arg1 u5 u6 u7 u12
  have u32 : ¬ P 236 := fun opp => c374 opp arg1 u5 u6 u7 u12
  have u33 : ¬ P 252 := fun opp => c1581 opp u12 u5
  have u34 : ¬ P 263 := fun opp => c1531 opp u8 u9
  have u35 : ¬ P 271 := fun opp => c1505 opp u8 u9
  have u36 : P 24 := Classical.byContradiction fun opp => c46 u2 opp
  have u37 : ¬ P 403 := fun opp => c3378 opp u36
  have u38 : ¬ P 411 := fun opp => c3373 opp u36
  have u39 : ¬ P 412 := fun opp => c3372 opp u36
  have u40 : ¬ P 303 := fun opp => c3447 opp u10
  have u41 : ¬ P 267 := fun opp => c1519 opp u8 u10
  have u42 : ¬ P 312 := fun opp => c3436 opp u10
  have u43 : ¬ P 243 := fun opp => c1619 opp u7 u5
  have u44 : ¬ P 251 := fun opp => c1583 opp u7 u5
  have u45 : ¬ P 399 := fun opp => c3295 opp u2 u36
  have u46 : ¬ P 395 := fun opp => c3292 opp u2 u36
  have u47 : ¬ P 410 := fun opp => c3302 opp u2 u36
  have u48 : ¬ P 408 := fun opp => c3301 opp u2 u36
  have u49 : ¬ P 406 := fun opp => c3300 opp u2 u36
  have u50 : ¬ P 404 := fun opp => c3299 opp u2 u36
  have u51 : ¬ P 402 := fun opp => c3297 opp u2 u36
  have u52 : ¬ P 400 := fun opp => c3296 opp u2 u36
  have u53 : ¬ P 398 := fun opp => c3294 opp u2 u36
  have u54 : ¬ P 396 := fun opp => c3293 opp u2 u36
  have u55 : ¬ P 414 := fun opp => c3305 opp u2 u36
  have u56 : ¬ P 255 := fun opp => c1565 opp u10 u9
  have u57 : ¬ P 259 := fun opp => c1542 opp u10 u9
  have u58 : ¬ P 290 := fun opp => c3244 opp u9 u5
  have u59 : ¬ P 288 := fun opp => c3243 opp u9 u5
  have u60 : ¬ P 286 := fun opp => c3242 opp u9 u5
  have u61 : ¬ P 284 := fun opp => c3241 opp u9 u5
  have u62 : ¬ P 282 := fun opp => c3239 opp u9 u5
  have u63 : ¬ P 280 := fun opp => c3238 opp u9 u5
  have u64 : ¬ P 278 := fun opp => c3236 opp u9 u5
  have u65 : ¬ P 276 := fun opp => c3235 opp u9 u5
  have u66 : ¬ P 283 := fun opp => c3469 opp u9
  have u67 : ¬ P 291 := fun opp => c3462 opp u9
  have u68 : ¬ P 292 := fun opp => c3461 opp u9
  have u69 : ¬ P 314 := fun opp => c3261 opp u6 u10
  have u70 : ¬ P 306 := fun opp => c3257 opp u6 u10
  have u71 : ¬ P 310 := fun opp => c3259 opp u6 u10
  have u72 : ¬ P 302 := fun opp => c3254 opp u6 u10
  have u73 : ¬ P 300 := fun opp => c3253 opp u6 u10
  have u74 : ¬ P 296 := fun opp => c3250 opp u6 u10
  have u75 : ¬ P 308 := fun opp => c3258 opp u6 u10
  have u76 : ¬ P 304 := fun opp => c3256 opp u6 u10
  have u77 : ¬ P 298 := fun opp => c3251 opp u6 u10
  have u78 : ¬ P 247 := fun opp => c1599 opp u7 u6
  have u79 : ¬ P 299 := fun opp => c3252 opp u6 u10
  have u80 : ¬ P 295 := fun opp => c3249 opp u6 u10
  have u81 : ¬ P 235 := fun opp => c1668 opp u6 u5
  have u82 : ¬ P 239 := fun opp => c1642 opp u6 u5
  have u83 : ¬ P 294 := fun opp => c3247 opp u5 u9
  have u84 : ¬ P 279 := fun opp => c3237 opp u5 u9
  have u85 : ¬ P 275 := fun opp => c3234 opp u5 u9
  have u86 : ¬ P 417 := fun opp => c947 opp arg0 u9
  have u87 : ¬ P 309 := fun opp => c3424 arg0 opp
  have u88 : ¬ P 305 := fun opp => c1294 arg0 opp u10
  have u89 : ¬ P 297 := fun opp => c1295 arg0 opp u9
  have u90 : ¬ P 285 := fun opp => c1296 arg0 opp u12
  have u91 : ¬ P 281 := fun opp => c1297 arg0 opp u8
  have u92 : ¬ P 261 := fun opp => c3425 arg0 opp
  have u93 : ¬ P 357 := fun opp => c3637 opp arg0 u9
  have u94 : ¬ P 257 := fun opp => c3660 arg0 opp u9
  have u95 : ¬ P 265 := fun opp => c3181 opp u89 u88 u87 u6
  have u96 : ¬ P 301 := fun opp => c3184 opp arg0 arg1
  have u97 : P 313 := Classical.byContradiction fun opp => c3248 opp u96 u72 u87 u40 u73 u80 u74 u79 u75 u76 u88 u70 u89 u71 u77 u42 u69
  have u98 : ¬ P 245 := fun opp => c768 u97 opp
  have u99 : ¬ P 413 := fun opp => c2970 u97 opp
  have u100 : ¬ P 293 := fun opp => c1342 u97 opp u13
  have u101 : ¬ P 249 := fun opp => c1345 u97 opp u13
  have u102 : ¬ P 233 := fun opp => c1347 u97 opp u36
  have u103 : ¬ P 289 := fun opp => c3665 u97 opp u12
  have u104 : ¬ P 229 := fun opp => c3666 u97 opp u2
  have u105 : P 277 := Classical.byContradiction fun opp => c3233 u103 opp u58 u90 u84 u63 u85 u65 u62 u91 u64 u68 u67 u66 u100 u61 u60 u59 u83
  have u106 : ¬ P 425 := fun opp => c916 opp u105 u1
  have u107 : ¬ P 269 := fun opp => c3783 opp arg0 arg1
  have u108 : P 273 := Classical.byContradiction fun opp => c402 u56 u22 u94 u21 u57 u20 u92 u19 u34 u18 u95 u17 u41 u16 u107 u15 u35 u23 opp u14
  have u109 : ¬ P 253 := fun opp => c776 u108 opp
  have u110 : ¬ P 237 := fun opp => c3785 opp arg0 arg1
  have u111 : P 241 := Classical.byContradiction fun opp => c371 u81 u32 u110 u28 u82 u31 opp u26 u43 u30 u98 u25 u78 u29 u101 u24 u44 u33 u109 u27
  have u112 : ¬ P 433 := fun opp => c875 opp u111 u3
  have u113 : ¬ P 361 := fun opp => c3779 opp u112 u106 u86 u11
  have u114 : P 7 := Classical.byContradiction fun opp => c3786 opp arg0 arg1
  have u115 : P 8 := Classical.byContradiction fun opp => c15 u114 opp
  have u116 : ¬ P 217 := fun opp => c1300 arg0 opp u114
  have u117 : P 9 := Classical.byContradiction fun opp => c17 u115 opp
  have u118 : ¬ P 3 := fun opp => c3107 opp u115 arg1
  have u119 : ¬ P 225 := fun opp => c1299 arg0 opp u115
  have u120 : ¬ P 397 := fun opp => c3139 opp u102 u118 u115 u104 u4
  have u121 : ¬ P 373 := fun opp => c1077 opp u108 u115
  have u122 : P 221 := Classical.byContradiction fun opp => c3138 u114 u119 u116 opp u102 u115 u104 u4
  have u123 : ¬ P 409 := fun opp => c3624 opp u117 u97
  have u124 : ¬ P 405 := fun opp => c3045 opp u121 u113 u93 u0 u1
  have u125 : ¬ P 401 := fun opp => c1000 opp u122 u118
  exact c3291 u125 u124 u53 u51 u45 u52 u46 u54 u37 u50 u123 u99 u48 u120 u47 u38 u39 u49 u55

private theorem r3788 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c3133 : C3133 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c43 : C43 P)
    (c46 : C46 P)
    (c51 : C51 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c584 : C584 P)
    (c581 : C581 P)
    (c578 : C578 P)
    (c575 : C575 P)
    (c572 : C572 P)
    (c569 : C569 P)
    (c566 : C566 P)
    (c560 : C560 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c3352 : C3352 P)
    (c1097 : C1097 P)
    (c3308 : C3308 P)
    (c3309 : C3309 P)
    (c3311 : C3311 P)
    (c3312 : C3312 P)
    (c3313 : C3313 P)
    (c3314 : C3314 P)
    (c3315 : C3315 P)
    (c3316 : C3316 P)
    (c3317 : C3317 P)
    (c3318 : C3318 P)
    (c3320 : C3320 P)
    (c3307 : C3307 P)
    (c3310 : C3310 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c3073 : C3073 P)
    (c3779 : C3779 P)
    (c3306 : C3306 P)
    (c3050 : C3050 P)
    (c890 : C890 P)
    (c3371 : C3371 P)
    (c557 : C557 P)
    : C3788 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg5 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : P 26 := Classical.byContradiction fun opp => c45 u2 opp
  have u4 : ¬ P 321 := fun opp => c3787 opp arg5
  have u5 : P 317 := Classical.byContradiction fun opp => c3177 u4 opp arg5
  have u6 : ¬ P 421 := fun opp => c933 opp u5 u3
  have u7 : ¬ P 417 := fun opp => c732 opp u5
  have u8 : ¬ P 333 := fun opp => c3133 opp arg5
  have u9 : P 30 := Classical.byContradiction fun opp => c50 u3 opp
  have u10 : P 31 := Classical.byContradiction fun opp => c57 u9 opp
  have u11 : P 22 := Classical.byContradiction fun opp => c43 u1 opp
  have u12 : P 24 := Classical.byContradiction fun opp => c46 u2 opp
  have u13 : P 27 := Classical.byContradiction fun opp => c51 u3 opp
  have u14 : ¬ P 358 := fun opp => c563 opp u0 u11 u12 u13 u10
  have u15 : ¬ P 374 := fun opp => c587 opp u0 u11 u12 u13 u10
  have u16 : ¬ P 372 := fun opp => c584 opp u0 u11 u12 u13 u10
  have u17 : ¬ P 370 := fun opp => c581 opp u0 u11 u12 u13 u10
  have u18 : ¬ P 368 := fun opp => c578 opp u0 u11 u12 u13 u10
  have u19 : ¬ P 366 := fun opp => c575 opp u0 u11 u12 u13 u10
  have u20 : ¬ P 364 := fun opp => c572 opp u0 u11 u12 u13 u10
  have u21 : ¬ P 362 := fun opp => c569 opp u0 u11 u12 u13 u10
  have u22 : ¬ P 360 := fun opp => c566 opp u0 u11 u12 u13 u10
  have u23 : ¬ P 356 := fun opp => c560 opp u0 u11 u12 u13 u10
  have u24 : ¬ P 363 := fun opp => c1112 opp u13 u11
  have u25 : ¬ P 371 := fun opp => c1086 opp u13 u11
  have u26 : ¬ P 432 := fun opp => c3352 u13 opp
  have u27 : ¬ P 367 := fun opp => c1097 opp u13 u12
  have u28 : ¬ P 416 := fun opp => c3308 opp u3 u13
  have u29 : ¬ P 418 := fun opp => c3309 opp u3 u13
  have u30 : ¬ P 420 := fun opp => c3311 opp u3 u13
  have u31 : ¬ P 422 := fun opp => c3312 opp u3 u13
  have u32 : ¬ P 423 := fun opp => c3313 opp u3 u13
  have u33 : ¬ P 424 := fun opp => c3314 opp u3 u13
  have u34 : ¬ P 426 := fun opp => c3315 opp u3 u13
  have u35 : ¬ P 428 := fun opp => c3316 opp u3 u13
  have u36 : ¬ P 430 := fun opp => c3317 opp u3 u13
  have u37 : ¬ P 431 := fun opp => c3318 opp u3 u13
  have u38 : ¬ P 434 := fun opp => c3320 opp u3 u13
  have u39 : ¬ P 415 := fun opp => c3307 opp u3 u13
  have u40 : ¬ P 419 := fun opp => c3310 u3 opp u13
  have u41 : ¬ P 355 := fun opp => c1139 opp u12 u11
  have u42 : ¬ P 359 := fun opp => c1128 opp u12 u11
  have u43 : ¬ P 409 := fun opp => c3073 opp arg0 u5 u3
  have u44 : ¬ P 361 := fun opp => c3779 opp arg0 arg1 u7 u3
  have u45 : P 429 := Classical.byContradiction fun opp => c3306 u6 opp u29 u38 u40 u30 u39 u28 u33 arg1 u34 u7 u35 arg0 u36 u31 u26 u37 u32
  have u46 : P 413 := Classical.byContradiction fun opp => c3050 u5 u4 arg3 u43 u8 opp arg5
  have u47 : ¬ P 369 := fun opp => c890 u45 opp u12
  have u48 : ¬ P 365 := fun opp => c3371 opp u46
  exact c557 u41 u23 arg2 u14 u42 u22 u44 u21 u24 u20 u48 u19 u27 u18 u47 u17 u25 u16 arg4 u15

private theorem r3789 (P : Nat → Prop)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
    (c1156 : C1156 P)
    (c57 : C57 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c723 : C723 P)
    (c3349 : C3349 P)
    (c868 : C868 P)
    (c867 : C867 P)
    (c526 : C526 P)
    : C3789 P := by
  intro arg0 arg1 arg2
  have u0 : P 21 := Classical.byContradiction fun opp => c41 arg2 opp
  have u1 : P 23 := Classical.byContradiction fun opp => c42 u0 opp
  have u2 : P 26 := Classical.byContradiction fun opp => c45 u1 opp
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 346 := fun opp => c544 opp arg2 u0 u1 u2 u3
  have u5 : ¬ P 342 := fun opp => c538 opp arg2 u0 u1 u2 u3
  have u6 : ¬ P 354 := fun opp => c556 opp arg2 u0 u1 u2 u3
  have u7 : ¬ P 348 := fun opp => c547 opp arg2 u0 u1 u2 u3
  have u8 : ¬ P 344 := fun opp => c541 opp arg2 u0 u1 u2 u3
  have u9 : ¬ P 340 := fun opp => c535 opp arg2 u0 u1 u2 u3
  have u10 : ¬ P 338 := fun opp => c532 opp arg2 u0 u1 u2 u3
  have u11 : ¬ P 336 := fun opp => c529 opp arg2 u0 u1 u2 u3
  have u12 : ¬ P 350 := fun opp => c550 opp arg2 u0 u1 u2 u3
  have u13 : ¬ P 352 := fun opp => c1156 opp u3 u0
  have u14 : P 31 := Classical.byContradiction fun opp => c57 u3 opp
  have u15 : ¬ P 343 := fun opp => c1197 opp u2 u0
  have u16 : ¬ P 351 := fun opp => c1158 opp u2 u0
  have u17 : ¬ P 347 := fun opp => c1178 opp u2 u1
  have u18 : ¬ P 335 := fun opp => c1222 opp u1 u0
  have u19 : ¬ P 339 := fun opp => c1211 opp u1 u0
  have u20 : ¬ P 341 := fun opp => c723 arg0 opp
  have u21 : ¬ P 337 := fun opp => c3349 opp arg0
  have u22 : ¬ P 345 := fun opp => c868 arg0 opp u14
  have u23 : ¬ P 349 := fun opp => c867 arg0 opp u1
  exact c526 u18 u11 u21 u10 u19 u9 u20 u5 u15 u8 u22 u4 u17 u7 u23 u12 u16 u13 arg1 u6

private theorem r3790 (P : Nat → Prop)
    (c43 : C43 P)
    (c3394 : C3394 P)
    (c3385 : C3385 P)
    (c3384 : C3384 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c3280 : C3280 P)
    (c3277 : C3277 P)
    (c3290 : C3290 P)
    (c3287 : C3287 P)
    (c3286 : C3286 P)
    (c3285 : C3285 P)
    (c3284 : C3284 P)
    (c3282 : C3282 P)
    (c3281 : C3281 P)
    (c3279 : C3279 P)
    (c3278 : C3278 P)
    (c727 : C727 P)
    (c3360 : C3360 P)
    (c912 : C912 P)
    (c911 : C911 P)
    (c3276 : C3276 P)
    : C3790 P := by
  intro arg0 arg1 arg2
  have u0 : P 22 := Classical.byContradiction fun opp => c43 arg2 opp
  have u1 : ¬ P 383 := fun opp => c3394 opp u0
  have u2 : ¬ P 391 := fun opp => c3385 opp u0
  have u3 : ¬ P 392 := fun opp => c3384 opp u0
  have u4 : P 23 := Classical.byContradiction fun opp => c42 arg2 opp
  have u5 : P 24 := Classical.byContradiction fun opp => c46 u4 opp
  have u6 : ¬ P 379 := fun opp => c3280 opp arg2 u0
  have u7 : ¬ P 375 := fun opp => c3277 opp arg2 u0
  have u8 : ¬ P 394 := fun opp => c3290 opp arg2 u0
  have u9 : ¬ P 390 := fun opp => c3287 opp arg2 u0
  have u10 : ¬ P 388 := fun opp => c3286 opp arg2 u0
  have u11 : ¬ P 386 := fun opp => c3285 opp arg2 u0
  have u12 : ¬ P 384 := fun opp => c3284 opp arg2 u0
  have u13 : ¬ P 382 := fun opp => c3282 opp arg2 u0
  have u14 : ¬ P 380 := fun opp => c3281 opp arg2 u0
  have u15 : ¬ P 378 := fun opp => c3279 opp arg2 u0
  have u16 : ¬ P 376 := fun opp => c3278 opp arg2 u0
  have u17 : ¬ P 381 := fun opp => c727 arg0 opp
  have u18 : ¬ P 389 := fun opp => c3360 opp arg0
  have u19 : ¬ P 377 := fun opp => c912 arg0 opp u5
  have u20 : ¬ P 385 := fun opp => c911 arg0 opp u0
  exact c3276 u20 u18 u15 u11 u8 u14 u7 u16 u6 u1 u13 u17 u19 u12 arg1 u9 u2 u3 u10

private theorem r3791 (P : Nat → Prop)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c1317 : C1317 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c51 : C51 P)
    (c3352 : C3352 P)
    (c3308 : C3308 P)
    (c3309 : C3309 P)
    (c3311 : C3311 P)
    (c3312 : C3312 P)
    (c3313 : C3313 P)
    (c3314 : C3314 P)
    (c3315 : C3315 P)
    (c3316 : C3316 P)
    (c3317 : C3317 P)
    (c3318 : C3318 P)
    (c3320 : C3320 P)
    (c3307 : C3307 P)
    (c3310 : C3310 P)
    (c17 : C17 P)
    (c1077 : C1077 P)
    (c1144 : C1144 P)
    (c3130 : C3130 P)
    (c3789 : C3789 P)
    (c3790 : C3790 P)
    (c3788 : C3788 P)
    (c3306 : C3306 P)
    (c3355 : C3355 P)
    : C3791 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 321 := fun opp => c3787 opp arg2
  have u1 : P 317 := Classical.byContradiction fun opp => c3177 u0 opp arg2
  have u2 : ¬ P 305 := fun opp => c1317 u1 opp arg1
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : ¬ P 421 := fun opp => c933 opp u1 u6
  have u8 : ¬ P 417 := fun opp => c732 opp u1
  have u9 : P 27 := Classical.byContradiction fun opp => c51 u6 opp
  have u10 : ¬ P 432 := fun opp => c3352 u9 opp
  have u11 : ¬ P 416 := fun opp => c3308 opp u6 u9
  have u12 : ¬ P 418 := fun opp => c3309 opp u6 u9
  have u13 : ¬ P 420 := fun opp => c3311 opp u6 u9
  have u14 : ¬ P 422 := fun opp => c3312 opp u6 u9
  have u15 : ¬ P 423 := fun opp => c3313 opp u6 u9
  have u16 : ¬ P 424 := fun opp => c3314 opp u6 u9
  have u17 : ¬ P 426 := fun opp => c3315 opp u6 u9
  have u18 : ¬ P 428 := fun opp => c3316 opp u6 u9
  have u19 : ¬ P 430 := fun opp => c3317 opp u6 u9
  have u20 : ¬ P 431 := fun opp => c3318 opp u6 u9
  have u21 : ¬ P 434 := fun opp => c3320 opp u6 u9
  have u22 : ¬ P 415 := fun opp => c3307 opp u6 u9
  have u23 : ¬ P 419 := fun opp => c3310 u6 opp u9
  have u24 : P 9 := Classical.byContradiction fun opp => c17 arg0 opp
  have u25 : ¬ P 373 := fun opp => c1077 opp arg1 arg0
  have u26 : ¬ P 353 := fun opp => c1144 opp arg1 arg0
  have u27 : ¬ P 393 := fun opp => c3130 opp u2 u1 u24 arg2
  have u28 : ¬ P 433 := fun opp => c3789 opp u26 u3
  have u29 : ¬ P 425 := fun opp => c3790 opp u27 u4
  have u30 : P 357 := Classical.byContradiction fun opp => c3788 u28 u29 opp u27 u25 arg2
  have u31 : P 429 := Classical.byContradiction fun opp => c3306 u7 opp u12 u21 u23 u13 u22 u11 u16 u29 u17 u8 u18 u28 u19 u14 u10 u20 u15
  exact c3355 u30 u31

private theorem r3792 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c1006 : C1006 P)
    (c999 : C999 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c933 : C933 P)
    (c732 : C732 P)
    (c51 : C51 P)
    (c3352 : C3352 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c46 : C46 P)
    (c3378 : C3378 P)
    (c3373 : C3373 P)
    (c3372 : C3372 P)
    (c3308 : C3308 P)
    (c3309 : C3309 P)
    (c3311 : C3311 P)
    (c3312 : C3312 P)
    (c3313 : C3313 P)
    (c3314 : C3314 P)
    (c3315 : C3315 P)
    (c3316 : C3316 P)
    (c3317 : C3317 P)
    (c3318 : C3318 P)
    (c3320 : C3320 P)
    (c3307 : C3307 P)
    (c3310 : C3310 P)
    (c3295 : C3295 P)
    (c3292 : C3292 P)
    (c3302 : C3302 P)
    (c3301 : C3301 P)
    (c3300 : C3300 P)
    (c3299 : C3299 P)
    (c3297 : C3297 P)
    (c3296 : C3296 P)
    (c3294 : C3294 P)
    (c3293 : C3293 P)
    (c3305 : C3305 P)
    (c3073 : C3073 P)
    (c3076 : C3076 P)
    (c3306 : C3306 P)
    (c3291 : C3291 P)
    (c3790 : C3790 P)
    (c961 : C961 P)
    : C3792 P := by
  intro arg0 arg1 arg2
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 22 := Classical.byContradiction fun opp => c43 u1 opp
  have u3 : ¬ P 321 := fun opp => c3787 opp arg2
  have u4 : P 317 := Classical.byContradiction fun opp => c3177 u3 opp arg2
  have u5 : ¬ P 397 := fun opp => c1006 opp u4 u2
  have u6 : ¬ P 401 := fun opp => c999 opp u4 u2
  have u7 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u8 : P 26 := Classical.byContradiction fun opp => c45 u7 opp
  have u9 : ¬ P 421 := fun opp => c933 opp u4 u8
  have u10 : ¬ P 417 := fun opp => c732 opp u4
  have u11 : P 27 := Classical.byContradiction fun opp => c51 u8 opp
  have u12 : ¬ P 432 := fun opp => c3352 u11 opp
  have u13 : P 30 := Classical.byContradiction fun opp => c50 u8 opp
  have u14 : P 31 := Classical.byContradiction fun opp => c57 u13 opp
  have u15 : P 24 := Classical.byContradiction fun opp => c46 u7 opp
  have u16 : ¬ P 403 := fun opp => c3378 opp u15
  have u17 : ¬ P 411 := fun opp => c3373 opp u15
  have u18 : ¬ P 412 := fun opp => c3372 opp u15
  have u19 : ¬ P 416 := fun opp => c3308 opp u8 u11
  have u20 : ¬ P 418 := fun opp => c3309 opp u8 u11
  have u21 : ¬ P 420 := fun opp => c3311 opp u8 u11
  have u22 : ¬ P 422 := fun opp => c3312 opp u8 u11
  have u23 : ¬ P 423 := fun opp => c3313 opp u8 u11
  have u24 : ¬ P 424 := fun opp => c3314 opp u8 u11
  have u25 : ¬ P 426 := fun opp => c3315 opp u8 u11
  have u26 : ¬ P 428 := fun opp => c3316 opp u8 u11
  have u27 : ¬ P 430 := fun opp => c3317 opp u8 u11
  have u28 : ¬ P 431 := fun opp => c3318 opp u8 u11
  have u29 : ¬ P 434 := fun opp => c3320 opp u8 u11
  have u30 : ¬ P 415 := fun opp => c3307 opp u8 u11
  have u31 : ¬ P 419 := fun opp => c3310 u8 opp u11
  have u32 : ¬ P 399 := fun opp => c3295 opp u7 u15
  have u33 : ¬ P 395 := fun opp => c3292 opp u7 u15
  have u34 : ¬ P 410 := fun opp => c3302 opp u7 u15
  have u35 : ¬ P 408 := fun opp => c3301 opp u7 u15
  have u36 : ¬ P 406 := fun opp => c3300 opp u7 u15
  have u37 : ¬ P 404 := fun opp => c3299 opp u7 u15
  have u38 : ¬ P 402 := fun opp => c3297 opp u7 u15
  have u39 : ¬ P 400 := fun opp => c3296 opp u7 u15
  have u40 : ¬ P 398 := fun opp => c3294 opp u7 u15
  have u41 : ¬ P 396 := fun opp => c3293 opp u7 u15
  have u42 : ¬ P 414 := fun opp => c3305 opp u7 u15
  have u43 : ¬ P 409 := fun opp => c3073 opp arg0 u4 u8
  have u44 : ¬ P 405 := fun opp => c3076 opp arg0 u4 u0
  have u45 : P 425 := Classical.byContradiction fun opp => c3306 u9 arg1 u20 u29 u31 u21 u30 u19 u24 opp u25 u10 u26 arg0 u27 u22 u12 u28 u23
  have u46 : P 413 := Classical.byContradiction fun opp => c3291 u6 u44 u40 u38 u32 u39 u33 u41 u16 u37 u43 opp u35 u5 u34 u17 u18 u36 u42
  have u47 : P 393 := Classical.byContradiction fun opp => c3790 u45 opp u1
  exact c961 u46 u47 u14

private theorem r3793 (P : Nat → Prop)
    (c3476 : C3476 P)
    (c776 : C776 P)
    (c19 : C19 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c3110 : C3110 P)
    (c3105 : C3105 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c395 : C395 P)
    (c389 : C389 P)
    (c383 : C383 P)
    (c401 : C401 P)
    (c377 : C377 P)
    (c392 : C392 P)
    (c386 : C386 P)
    (c380 : C380 P)
    (c374 : C374 P)
    (c1581 : C1581 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c875 : C875 P)
    (c2412 : C2412 P)
    (c371 : C371 P)
    : C3793 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 249 := fun opp => c3476 arg1 opp
  have u1 : ¬ P 253 := fun opp => c776 arg1 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u3 : ¬ P 321 := fun opp => c3787 opp arg2
  have u4 : P 317 := Classical.byContradiction fun opp => c3177 u3 opp arg2
  have u5 : ¬ P 237 := fun opp => c3110 u4 opp u2
  have u6 : ¬ P 2 := fun opp => c3105 opp arg2
  have u7 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u8 : P 13 := Classical.byContradiction fun opp => c22 u7 opp
  have u9 : P 16 := Classical.byContradiction fun opp => c27 u8 opp
  have u10 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u11 : P 23 := Classical.byContradiction fun opp => c42 u10 opp
  have u12 : P 26 := Classical.byContradiction fun opp => c45 u11 opp
  have u13 : P 30 := Classical.byContradiction fun opp => c50 u12 opp
  have u14 : ¬ P 250 := fun opp => c395 opp arg2 u7 u8 u9 u13
  have u15 : ¬ P 246 := fun opp => c389 opp arg2 u7 u8 u9 u13
  have u16 : ¬ P 242 := fun opp => c383 opp arg2 u7 u8 u9 u13
  have u17 : ¬ P 254 := fun opp => c401 opp arg2 u7 u8 u9 u13
  have u18 : ¬ P 238 := fun opp => c377 opp arg2 u7 u8 u9 u13
  have u19 : ¬ P 248 := fun opp => c392 opp arg2 u7 u8 u9 u13
  have u20 : ¬ P 244 := fun opp => c386 opp arg2 u7 u8 u9 u13
  have u21 : ¬ P 240 := fun opp => c380 opp arg2 u7 u8 u9 u13
  have u22 : ¬ P 236 := fun opp => c374 opp arg2 u7 u8 u9 u13
  have u23 : ¬ P 252 := fun opp => c1581 opp u13 u7
  have u24 : ¬ P 243 := fun opp => c1619 opp u9 u7
  have u25 : ¬ P 251 := fun opp => c1583 opp u9 u7
  have u26 : ¬ P 247 := fun opp => c1599 opp u9 u8
  have u27 : ¬ P 235 := fun opp => c1668 opp u8 u7
  have u28 : ¬ P 239 := fun opp => c1642 opp u8 u7
  have u29 : ¬ P 241 := fun opp => c875 arg0 opp u6
  have u30 : ¬ P 245 := fun opp => c2412 arg0 opp u7 u6
  exact c371 u27 u22 u5 u18 u28 u21 u29 u16 u24 u20 u30 u15 u26 u19 u0 u14 u25 u23 u1 u17

private theorem r3794 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c1006 : C1006 P)
    (c999 : C999 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c46 : C46 P)
    (c51 : C51 P)
    (c563 : C563 P)
    (c587 : C587 P)
    (c584 : C584 P)
    (c581 : C581 P)
    (c578 : C578 P)
    (c575 : C575 P)
    (c572 : C572 P)
    (c569 : C569 P)
    (c566 : C566 P)
    (c560 : C560 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c3378 : C3378 P)
    (c3373 : C3373 P)
    (c3372 : C3372 P)
    (c1097 : C1097 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c3295 : C3295 P)
    (c3292 : C3292 P)
    (c3302 : C3302 P)
    (c3301 : C3301 P)
    (c3300 : C3300 P)
    (c3299 : C3299 P)
    (c3297 : C3297 P)
    (c3296 : C3296 P)
    (c3294 : C3294 P)
    (c3293 : C3293 P)
    (c3305 : C3305 P)
    (c3791 : C3791 P)
    (c1078 : C1078 P)
    (c3793 : C3793 P)
    (c3073 : C3073 P)
    (c3076 : C3076 P)
    (c3792 : C3792 P)
    (c3291 : C3291 P)
    (c725 : C725 P)
    (c3355 : C3355 P)
    (c890 : C890 P)
    (c3371 : C3371 P)
    (c557 : C557 P)
    : C3794 P := by
  intro arg0 arg1
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 22 := Classical.byContradiction fun opp => c43 u1 opp
  have u3 : ¬ P 321 := fun opp => c3787 opp arg1
  have u4 : P 317 := Classical.byContradiction fun opp => c3177 u3 opp arg1
  have u5 : ¬ P 397 := fun opp => c1006 opp u4 u2
  have u6 : ¬ P 401 := fun opp => c999 opp u4 u2
  have u7 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u8 : P 26 := Classical.byContradiction fun opp => c45 u7 opp
  have u9 : P 30 := Classical.byContradiction fun opp => c50 u8 opp
  have u10 : P 31 := Classical.byContradiction fun opp => c57 u9 opp
  have u11 : P 24 := Classical.byContradiction fun opp => c46 u7 opp
  have u12 : P 27 := Classical.byContradiction fun opp => c51 u8 opp
  have u13 : ¬ P 358 := fun opp => c563 opp u0 u2 u11 u12 u10
  have u14 : ¬ P 374 := fun opp => c587 opp u0 u2 u11 u12 u10
  have u15 : ¬ P 372 := fun opp => c584 opp u0 u2 u11 u12 u10
  have u16 : ¬ P 370 := fun opp => c581 opp u0 u2 u11 u12 u10
  have u17 : ¬ P 368 := fun opp => c578 opp u0 u2 u11 u12 u10
  have u18 : ¬ P 366 := fun opp => c575 opp u0 u2 u11 u12 u10
  have u19 : ¬ P 364 := fun opp => c572 opp u0 u2 u11 u12 u10
  have u20 : ¬ P 362 := fun opp => c569 opp u0 u2 u11 u12 u10
  have u21 : ¬ P 360 := fun opp => c566 opp u0 u2 u11 u12 u10
  have u22 : ¬ P 356 := fun opp => c560 opp u0 u2 u11 u12 u10
  have u23 : ¬ P 363 := fun opp => c1112 opp u12 u2
  have u24 : ¬ P 371 := fun opp => c1086 opp u12 u2
  have u25 : ¬ P 403 := fun opp => c3378 opp u11
  have u26 : ¬ P 411 := fun opp => c3373 opp u11
  have u27 : ¬ P 412 := fun opp => c3372 opp u11
  have u28 : ¬ P 367 := fun opp => c1097 opp u12 u11
  have u29 : ¬ P 355 := fun opp => c1139 opp u11 u2
  have u30 : ¬ P 359 := fun opp => c1128 opp u11 u2
  have u31 : ¬ P 399 := fun opp => c3295 opp u7 u11
  have u32 : ¬ P 395 := fun opp => c3292 opp u7 u11
  have u33 : ¬ P 410 := fun opp => c3302 opp u7 u11
  have u34 : ¬ P 408 := fun opp => c3301 opp u7 u11
  have u35 : ¬ P 406 := fun opp => c3300 opp u7 u11
  have u36 : ¬ P 404 := fun opp => c3299 opp u7 u11
  have u37 : ¬ P 402 := fun opp => c3297 opp u7 u11
  have u38 : ¬ P 400 := fun opp => c3296 opp u7 u11
  have u39 : ¬ P 398 := fun opp => c3294 opp u7 u11
  have u40 : ¬ P 396 := fun opp => c3293 opp u7 u11
  have u41 : ¬ P 414 := fun opp => c3305 opp u7 u11
  have u42 : ¬ P 8 := fun opp => c3791 opp arg0 arg1
  have u43 : ¬ P 373 := fun opp => c1078 opp arg0 u42
  have u44 : ¬ P 433 := fun opp => c3793 opp arg0 arg1
  have u45 : ¬ P 409 := fun opp => c3073 opp u44 u4 u8
  have u46 : ¬ P 405 := fun opp => c3076 opp u44 u4 u0
  have u47 : P 429 := Classical.byContradiction fun opp => c3792 u44 opp arg1
  have u48 : P 413 := Classical.byContradiction fun opp => c3291 u6 u46 u39 u37 u31 u38 u32 u40 u25 u36 u45 opp u34 u5 u33 u26 u27 u35 u41
  have u49 : ¬ P 361 := fun opp => c725 u47 opp
  have u50 : ¬ P 357 := fun opp => c3355 opp u47
  have u51 : ¬ P 369 := fun opp => c890 u47 opp u11
  have u52 : ¬ P 365 := fun opp => c3371 opp u48
  exact c557 u29 u22 u50 u13 u30 u21 u49 u20 u23 u19 u52 u18 u28 u17 u51 u16 u24 u15 u43 u14

private theorem r3795 (P : Nat → Prop)
    (c3792 : C3792 P)
    (c3356 : C3356 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c3305 : C3305 P)
    (c3300 : C3300 P)
    (c3372 : C3372 P)
    (c3373 : C3373 P)
    (c3302 : C3302 P)
    (c45 : C45 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c3073 : C3073 P)
    (c3301 : C3301 P)
    (c43 : C43 P)
    (c999 : C999 P)
    (c1006 : C1006 P)
    (c3299 : C3299 P)
    (c3378 : C3378 P)
    (c3293 : C3293 P)
    (c3292 : C3292 P)
    (c3296 : C3296 P)
    (c3295 : C3295 P)
    (c3297 : C3297 P)
    (c3294 : C3294 P)
    (c3076 : C3076 P)
    (c3291 : C3291 P)
    (c3794 : C3794 P)
    (c3110 : C3110 P)
    (c3180 : C3180 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c28 : C28 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c432 : C432 P)
    (c426 : C426 P)
    (c423 : C423 P)
    (c420 : C420 P)
    (c417 : C417 P)
    (c414 : C414 P)
    (c411 : C411 P)
    (c408 : C408 P)
    (c405 : C405 P)
    (c1503 : C1503 P)
    (c1531 : C1531 P)
    (c1505 : C1505 P)
    (c1519 : C1519 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c6 : C6 P)
    (c11 : C11 P)
    (c893 : C893 P)
    (c3622 : C3622 P)
    (c402 : C402 P)
    : C3795 P := by
  intro arg0 arg1 arg2
  have u0 : P 429 := Classical.byContradiction fun opp => c3792 arg1 opp arg2
  have u1 : ¬ P 257 := fun opp => c3356 u0 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : P 23 := Classical.byContradiction fun opp => c42 u3 opp
  have u5 : P 24 := Classical.byContradiction fun opp => c46 u4 opp
  have u6 : ¬ P 414 := fun opp => c3305 opp u4 u5
  have u7 : ¬ P 406 := fun opp => c3300 opp u4 u5
  have u8 : ¬ P 412 := fun opp => c3372 opp u5
  have u9 : ¬ P 411 := fun opp => c3373 opp u5
  have u10 : ¬ P 410 := fun opp => c3302 opp u4 u5
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u4 opp
  have u12 : ¬ P 321 := fun opp => c3787 opp arg2
  have u13 : P 317 := Classical.byContradiction fun opp => c3177 u12 opp arg2
  have u14 : ¬ P 409 := fun opp => c3073 opp arg1 u13 u11
  have u15 : ¬ P 408 := fun opp => c3301 opp u4 u5
  have u16 : P 22 := Classical.byContradiction fun opp => c43 u3 opp
  have u17 : ¬ P 401 := fun opp => c999 opp u13 u16
  have u18 : ¬ P 397 := fun opp => c1006 opp u13 u16
  have u19 : ¬ P 404 := fun opp => c3299 opp u4 u5
  have u20 : ¬ P 403 := fun opp => c3378 opp u5
  have u21 : ¬ P 396 := fun opp => c3293 opp u4 u5
  have u22 : ¬ P 395 := fun opp => c3292 opp u4 u5
  have u23 : ¬ P 400 := fun opp => c3296 opp u4 u5
  have u24 : ¬ P 399 := fun opp => c3295 opp u4 u5
  have u25 : ¬ P 402 := fun opp => c3297 opp u4 u5
  have u26 : ¬ P 398 := fun opp => c3294 opp u4 u5
  have u27 : ¬ P 405 := fun opp => c3076 opp arg1 u13 u2
  have u28 : P 413 := Classical.byContradiction fun opp => c3291 u17 u27 u26 u25 u24 u23 u22 u21 u20 u19 u14 opp u15 u18 u10 u9 u8 u7 u6
  have u29 : ¬ P 273 := fun opp => c3794 opp arg2
  have u30 : ¬ P 237 := fun opp => c3110 u13 opp u2
  have u31 : ¬ P 269 := fun opp => c3180 opp u30 arg2
  have u32 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u33 : P 13 := Classical.byContradiction fun opp => c22 u32 opp
  have u34 : P 16 := Classical.byContradiction fun opp => c27 u33 opp
  have u35 : P 17 := Classical.byContradiction fun opp => c35 u34 opp
  have u36 : P 12 := Classical.byContradiction fun opp => c23 u32 opp
  have u37 : P 14 := Classical.byContradiction fun opp => c28 u33 opp
  have u38 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u39 : P 31 := Classical.byContradiction fun opp => c57 u38 opp
  have u40 : ¬ P 274 := fun opp => c432 opp arg2 u36 u37 u35 u39
  have u41 : ¬ P 270 := fun opp => c426 opp arg2 u36 u37 u35 u39
  have u42 : ¬ P 268 := fun opp => c423 opp arg2 u36 u37 u35 u39
  have u43 : ¬ P 266 := fun opp => c420 opp arg2 u36 u37 u35 u39
  have u44 : ¬ P 264 := fun opp => c417 opp arg2 u36 u37 u35 u39
  have u45 : ¬ P 262 := fun opp => c414 opp arg2 u36 u37 u35 u39
  have u46 : ¬ P 260 := fun opp => c411 opp arg2 u36 u37 u35 u39
  have u47 : ¬ P 258 := fun opp => c408 opp arg2 u36 u37 u35 u39
  have u48 : ¬ P 256 := fun opp => c405 opp arg2 u36 u37 u35 u39
  have u49 : ¬ P 272 := fun opp => c1503 opp u39 u36
  have u50 : ¬ P 263 := fun opp => c1531 opp u35 u36
  have u51 : ¬ P 271 := fun opp => c1505 opp u35 u36
  have u52 : ¬ P 267 := fun opp => c1519 opp u35 u37
  have u53 : ¬ P 255 := fun opp => c1565 opp u37 u36
  have u54 : ¬ P 259 := fun opp => c1542 opp u37 u36
  have u55 : ¬ P 3 := fun opp => c6 opp arg0
  have u56 : ¬ P 5 := fun opp => c11 opp arg0
  have u57 : ¬ P 261 := fun opp => c893 u0 opp u55
  have u58 : ¬ P 265 := fun opp => c3622 opp u28 u56
  exact c402 u53 u48 u1 u47 u54 u46 u57 u45 u50 u44 u58 u43 u52 u42 u31 u41 u51 u49 u29 u40

private theorem r3796 (P : Nat → Prop)
    (c3792 : C3792 P)
    (c726 : C726 P)
    (c3795 : C3795 P)
    (c13 : C13 P)
    (c3135 : C3135 P)
    (c3107 : C3107 P)
    (c897 : C897 P)
    : C3796 P := by
  intro arg0 arg1
  have u0 : P 429 := Classical.byContradiction fun opp => c3792 arg0 opp arg1
  have u1 : ¬ P 177 := fun opp => c726 u0 opp
  have u2 : P 6 := Classical.byContradiction fun opp => c3795 opp arg0 arg1
  have u3 : P 8 := Classical.byContradiction fun opp => c13 u2 opp
  have u4 : P 181 := Classical.byContradiction fun opp => c3135 u2 u1 u3 opp arg1
  have u5 : ¬ P 3 := fun opp => c3107 opp u3 arg1
  exact c897 u0 u4 u5

private theorem r3797 (P : Nat → Prop)
    (c19 : C19 P)
    (c20 : C20 P)
    (c41 : C41 P)
    (c22 : C22 P)
    (c23 : C23 P)
    (c42 : C42 P)
    (c27 : C27 P)
    (c28 : C28 P)
    (c1542 : C1542 P)
    (c1565 : C1565 P)
    (c45 : C45 P)
    (c35 : C35 P)
    (c1519 : C1519 P)
    (c50 : C50 P)
    (c1505 : C1505 P)
    (c1531 : C1531 P)
    (c57 : C57 P)
    (c1503 : C1503 P)
    (c405 : C405 P)
    (c408 : C408 P)
    (c411 : C411 P)
    (c414 : C414 P)
    (c417 : C417 P)
    (c420 : C420 P)
    (c423 : C423 P)
    (c426 : C426 P)
    (c432 : C432 P)
    (c3105 : C3105 P)
    (c3787 : C3787 P)
    (c3177 : C3177 P)
    (c1321 : C1321 P)
    (c3110 : C3110 P)
    (c3180 : C3180 P)
    (c3794 : C3794 P)
    (c3796 : C3796 P)
    (c3617 : C3617 P)
    (c3616 : C3616 P)
    (c402 : C402 P)
    (c771 : C771 P)
    (c3443 : C3443 P)
    (c3181 : C3181 P)
    : C3797 P := by
  intro arg0
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg0 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg0 opp
  have u2 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u3 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u4 : P 12 := Classical.byContradiction fun opp => c23 u1 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u2 opp
  have u6 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u7 : P 14 := Classical.byContradiction fun opp => c28 u3 opp
  have u8 : ¬ P 259 := fun opp => c1542 opp u7 u4
  have u9 : ¬ P 255 := fun opp => c1565 opp u7 u4
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u11 : P 17 := Classical.byContradiction fun opp => c35 u6 opp
  have u12 : ¬ P 267 := fun opp => c1519 opp u11 u7
  have u13 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u14 : ¬ P 271 := fun opp => c1505 opp u11 u4
  have u15 : ¬ P 263 := fun opp => c1531 opp u11 u4
  have u16 : P 31 := Classical.byContradiction fun opp => c57 u13 opp
  have u17 : ¬ P 272 := fun opp => c1503 opp u16 u4
  have u18 : ¬ P 256 := fun opp => c405 opp arg0 u4 u7 u11 u16
  have u19 : ¬ P 258 := fun opp => c408 opp arg0 u4 u7 u11 u16
  have u20 : ¬ P 260 := fun opp => c411 opp arg0 u4 u7 u11 u16
  have u21 : ¬ P 262 := fun opp => c414 opp arg0 u4 u7 u11 u16
  have u22 : ¬ P 264 := fun opp => c417 opp arg0 u4 u7 u11 u16
  have u23 : ¬ P 266 := fun opp => c420 opp arg0 u4 u7 u11 u16
  have u24 : ¬ P 268 := fun opp => c423 opp arg0 u4 u7 u11 u16
  have u25 : ¬ P 270 := fun opp => c426 opp arg0 u4 u7 u11 u16
  have u26 : ¬ P 274 := fun opp => c432 opp arg0 u4 u7 u11 u16
  have u27 : ¬ P 2 := fun opp => c3105 opp arg0
  have u28 : ¬ P 321 := fun opp => c3787 opp arg0
  have u29 : P 317 := Classical.byContradiction fun opp => c3177 u28 opp arg0
  have u30 : ¬ P 297 := fun opp => c1321 u29 opp u4
  have u31 : ¬ P 237 := fun opp => c3110 u29 opp u0
  have u32 : ¬ P 269 := fun opp => c3180 opp u31 arg0
  have u33 : ¬ P 273 := fun opp => c3794 opp arg0
  have u34 : P 433 := Classical.byContradiction fun opp => c3796 opp arg0
  have u35 : ¬ P 257 := fun opp => c3617 u34 opp
  have u36 : ¬ P 261 := fun opp => c3616 opp u34 u27
  have u37 : P 265 := Classical.byContradiction fun opp => c402 u9 u18 u35 u19 u8 u20 u36 u21 u15 u22 opp u23 u12 u24 u32 u25 u14 u17 u33 u26
  have u38 : ¬ P 309 := fun opp => c771 opp u37
  have u39 : ¬ P 305 := fun opp => c3443 opp u37
  exact c3181 u37 u30 u39 u38 u3

private theorem r3798 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c7 : C7 P)
    : C3798 P := by
  intro arg0
  have u0 : ¬ P 10 := fun opp => c3797 opp
  exact c7 arg0 u0

private theorem r3799 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c2355 : C2355 P)
    : C3799 P := by
  intro arg0
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  exact c2355 arg0 u1 u0

private theorem r3800 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c2365 : C2365 P)
    : C3800 P := by
  intro arg0
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  exact c2365 arg0 u1 u0

theorem deriveD13 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB11 : B11 P)
    (hB12 : B12 P)
    (hB13 : B13 P)
    (hB16 : B16 P)
    (hB17 : B17 P)
    (hB18 : B18 P)
    (hB19 : B19 P)
    (hB20 : B20 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB23 : B23 P)
    (hB24 : B24 P)
    (hB25 : B25 P)
    (hB26 : B26 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB45 : B45 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB55 : B55 P)
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB63 : B63 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD1 : D1 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD12 : D12 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD4 : D4 P)
    (hD5 : D5 P)
    (hD6 : D6 P)
    (hD7 : D7 P)
    (hD8 : D8 P)
    (hD9 : D9 P)
    : D13 P := by
  have c3769 := r3769 P hD2.c3000 hD3.c3009 hD1.c2964
  have c3770 := r3770 P hD2.c2999 hD2.c2971
  have c3771 := r3771 P hD7.c3180 hD9.c3350 hB0.c19 hB0.c41 hB0.c20 hB0.c23 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB0.c27 hB0.c35 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hB20.c916 hD4.c3064 hD12.c3666 hB1.c46 hB29.c1347 hD10.c3426 hB21.c947 hD5.c3105 hB37.c1671 hB1.c51 hD9.c3352 hD9.c3308 hD9.c3309 hD9.c3311 hD9.c3312 hD9.c3313 hD9.c3314 hD9.c3315 hD9.c3316 hD9.c3317 hD9.c3318 hD9.c3320 hD9.c3307 hD9.c3310 hD5.c3107 hB42.c1905 hB28.c1299 hB53.c2415 hD5.c3135 hD6.c3169 hD9.c3306 hB28.c1300 hB20.c935 hD5.c3138
  have c3772 := r3772 P hB0.c20 hB0.c22 hD10.c3424 hB0.c28 hB28.c1294 hB0.c23 hB28.c1295 hD7.c3181 hD12.c3660 hD10.c3425 hB0.c27 hB0.c35 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB33.c1519 hB34.c1565 hB34.c1542 hD7.c3186 hB8.c402 c3771 hB0.c15 hD7.c3183
  have c3773 := r3773 P c3771 hB0.c15 hD5.c3105 hB0.c3 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hD10.c3426 hB0.c20 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB0.c23 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD7.c3180 hD12.c3642 hD6.c3144 hB63.c2839 hB63.c2838 hB25.c1152 hB25.c1149 hB25.c1147 hB0.c13 hB0.c6 hB56.c2556 hB48.c2199 hB48.c2191 hB0.c35 hB42.c1904 hB42.c1896 hB1.c51 hB41.c1882 hB42.c1910 hB42.c1892 hB42.c1908 hB41.c1890 c3772 hB0.c1 hB53.c2393 hB52.c2385 hB41.c1866 hB41.c1862 hB41.c1847 hB40.c1842 hB53.c2391 hB52.c2383 hD5.c3128 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB40.c1817 hB48.c2197 hB48.c2193 hB48.c2186 hB18.c838 hB48.c2168 hB36.c1662 hB1.c61 hD1.c2963 hD12.c3698 hD11.c3561 hD12.c3717 hB6.c278
  have c3774 := r3774 P c3771 hB0.c15 hD5.c3105 hB0.c3 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hD10.c3426 hB0.c20 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB0.c23 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD7.c3180 hD12.c3642 hD6.c3144 hB63.c2839 hB63.c2838 hB55.c2500 hB55.c2499 hB25.c1152 hB25.c1150 hB0.c13 hB0.c6 hB56.c2556 hB50.c2276 hB50.c2269 hB0.c43 hB50.c2256 hB48.c2198 hB48.c2190 hB48.c2199 hB48.c2191 hB49.c2211 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 c3772 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB1.c57 hD11.c3561 hB41.c1876 hB41.c1877 hD6.c3152 hD6.c3166 hB1.c61
  have c3775 := r3775 P c3771 hB0.c15 hD5.c3105 hB0.c3 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hD10.c3426 hB0.c20 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB0.c23 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD7.c3180 hD12.c3642 hD6.c3144 hB63.c2839 hB63.c2838 hB55.c2500 hB55.c2499 hB25.c1152 hB25.c1150 hB0.c13 hB0.c6 hB56.c2556 hB50.c2276 hB50.c2269 hB0.c43 hB50.c2256 hB48.c2198 hB48.c2190 hB48.c2199 hB48.c2191 hB49.c2211 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 c3772 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB1.c57 hB17.c806 hB41.c1857 hD12.c3717 hD6.c3166 hD6.c3152 hB1.c61
  have c3776 := r3776 P c3771 hB0.c15 hD5.c3105 hB0.c3 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hD10.c3426 hB0.c20 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB0.c23 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD7.c3180 hD12.c3642 hD6.c3144 hB63.c2839 hB63.c2838 hB55.c2500 hB55.c2499 hB25.c1152 hB25.c1150 c3772 hB0.c1 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hD11.c3556 hD12.c3698 hD7.c3172 hB1.c61
  have c3777 := r3777 P hB33.c1513 hB57.c2572
  have c3778 := r3778 P hB19.c899 hD6.c3150
  have c3779 := r3779 P hB1.c51 hD9.c3352 hD9.c3308 hD9.c3309 hD9.c3311 hD9.c3312 hD9.c3313 hD9.c3314 hD9.c3315 hD9.c3316 hD9.c3317 hD9.c3318 hD9.c3320 hD9.c3307 hD9.c3310 hB16.c725 hD9.c3366 hD9.c3306
  have c3780 := r3780 P hB29.c1349 hB24.c1107
  have c3781 := r3781 P hB0.c20 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB0.c23 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB1.c46 hB24.c1097 hB1.c50 hB1.c57 hB0.c43 hB12.c563 hB13.c587 hD10.c3426 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD7.c3180 c3771 hB0.c15 hD12.c3642 hD6.c3144 hB16.c747 hB12.c560 hB12.c575 hB12.c578 hB12.c569 hB25.c1139 hB25.c1128 hB12.c566 hB24.c1112 hB12.c581 hD12.c3637 hB24.c1086 hB12.c572 hB12.c584 hD10.c3397 hB21.c947 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB0.c35 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hB20.c916 hD9.c3350 c3779 hB12.c557 c3780 c3778 c3777 c3776 hB25.c1147 hB0.c13 hB42.c1904 hB42.c1896 hB41.c1882 hB42.c1910 hB42.c1892 hB42.c1908 hB41.c1890 hB41.c1866 hB41.c1862 hB41.c1847 hB40.c1842 hD5.c3128 hD5.c3105 hB0.c3 hB40.c1817 c3773 c3775 c3774 hB6.c278
  have c3782 := r3782 P hB0.c20 hB0.c23 hB21.c947 hD7.c3180 hD9.c3350 c3778 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 c3777 c3771 hB0.c15 hD5.c3105 hB0.c3 hD10.c3426 hD4.c3064 hD6.c3162 hB0.c27 hD12.c3740 hD12.c3642 hD6.c3144 hB63.c2839 hB63.c2838 hB55.c2500 hB55.c2499 hB25.c1152 hB25.c1150 hB0.c13 hB0.c6 hB50.c2276 hB50.c2269 hB0.c43 hB50.c2256 hB49.c2211 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 c3772 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB40.c1835 hB60.c2708 hD6.c3166 hD6.c3167 hD6.c3170 hB1.c61
  have c3783 := r3783 P hB0.c19 hB0.c41 hB0.c20 hB0.c23 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB0.c27 hB0.c35 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hB20.c916 hD10.c3426 hD4.c3064 hD6.c3162 hD12.c3637 hB21.c947 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB24.c1097 hB25.c1139 hB25.c1128 hD12.c3740 hD7.c3180 c3771 hD9.c3350 hB0.c15 hD12.c3642 hD6.c3144 hB16.c747 hD10.c3397 c3779 hB12.c557 c3782 hB24.c1106 c3781
  have c3784 := r3784 P hB0.c20 hB0.c23 hD12.c3660 hB0.c22 hB0.c27 hB0.c35 hB0.c28 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hD10.c3424 hB28.c1294 hB28.c1295 hD7.c3181 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hD10.c3425 hB34.c1531 c3783 hB8.c402 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hD8.c3257 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD8.c3254 hD7.c3184 hD7.c3248 hB16.c760 hB26.c1202 hD6.c3163 hB33.c1497 hD4.c3064 hB57.c2604 hB21.c947 hD9.c3350 c3778 hB0.c13 hB0.c6 hB50.c2276 hB50.c2263 hB50.c2279 hD5.c3105 hB0.c3 hB0.c1 hB50.c2265 hB50.c2281 hB0.c43 hB49.c2211 hB50.c2256 hB57.c2605 hB50.c2269 hD6.c3166 hB0.c15 hB57.c2606 hB57.c2607 hB33.c1500 hB33.c1499 c3772 hD10.c3426 hD6.c3162 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hB17.c768 hD12.c3637 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB63.c2838 hB63.c2839 hD6.c3168 hB1.c61 hD6.c3170
  have c3785 := r3785 P hB0.c20 hB0.c23 hD12.c3660 hB0.c22 hB0.c27 hB0.c35 hB0.c28 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hD10.c3424 hB28.c1294 hB28.c1295 hD7.c3181 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hD10.c3425 hB34.c1531 c3783 hB8.c402 c3772 hD10.c3426 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hD8.c3257 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD8.c3254 hD7.c3184 hD7.c3248 hD4.c3064 hD6.c3162 hD5.c3105 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hB17.c768 hD12.c3637 hB21.c947 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB0.c43 hB16.c760 hD9.c3350 hB26.c1202 c3778 hD6.c3163 hB0.c13 hB0.c15 hB33.c1497 hB33.c1499 hB57.c2605 hB57.c2604 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB33.c1500 hB57.c2607 hB57.c2606 hD12.c3599 hD12.c3601 hD11.c3569 hD12.c3572 hD12.c3597 hD12.c3598 hB50.c2256 hB50.c2269 hB50.c2276 hB56.c2556 hD6.c3166 hD6.c3165 c3784 hD6.c3144 hB55.c2506 hB55.c2515 hB55.c2516 hB45.c2049 hB45.c2059 hB45.c2048 hB45.c2058 hD6.c3168 hB1.c61 hD7.c3174 hB29.c1349
  have c3786 := r3786 P hB0.c20 hB0.c23 hB21.c947 hD5.c3105 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hD8.c3261 hD10.c3436 hD8.c3251 hD8.c3259 hB28.c1295 hD8.c3257 hB28.c1294 hD8.c3256 hD8.c3258 hD8.c3252 hD7.c3250 hD7.c3249 hD8.c3253 hD11.c3447 hD10.c3424 hD8.c3254 hD7.c3184 hD7.c3248 hB29.c1345 hB0.c27 hB35.c1583 hB35.c1581 hD12.c3660 hB0.c35 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hD7.c3181 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hD10.c3425 hB34.c1531 c3783 hB8.c402 hB17.c776 hB17.c768 hB8.c377 hB8.c392 hB35.c1599 hB8.c395 hB36.c1642 hB8.c386 hB35.c1619 hB8.c374 hB37.c1668 hB8.c380 hB8.c401 hB8.c389 hB8.c383 c3785 hB8.c371 hB19.c875 c3778 hD10.c3426 hD4.c3064 hD6.c3162 hB59.c2671 hB36.c1637 c3772 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hD7.c3247 hD7.c3243 hD7.c3242 hD7.c3241 hB29.c1342 hD11.c3469 hD11.c3462 hD11.c3461 hD7.c3236 hB28.c1297 hD7.c3239 hD7.c3235 hD7.c3234 hD7.c3238 hD7.c3237 hB28.c1296 hD7.c3244 hD12.c3665 hD7.c3233 hD12.c3666 hB1.c46 hB29.c1347 hD12.c3637 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB37.c1671 hB0.c43 hD11.c3504 hB33.c1498 hB33.c1500 hB57.c2607 hB57.c2606 hD6.c3169 hB0.c13 hB33.c1497 hB57.c2605 hB57.c2604 hD6.c3168 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hD7.c3172 hB50.c2256 hB50.c2269 hB50.c2276 hB1.c61 hD6.c3170
  have c3787 := r3787 P hB0.c19 hB0.c41 hB0.c42 hD5.c3105 hB37.c1671 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB0.c23 hB0.c28 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB34.c1531 hB33.c1505 hB1.c46 hD9.c3378 hD9.c3373 hD9.c3372 hD11.c3447 hB33.c1519 hD10.c3436 hB35.c1619 hB35.c1583 hD8.c3295 hD8.c3292 hD9.c3302 hD8.c3301 hD8.c3300 hD8.c3299 hD8.c3297 hD8.c3296 hD8.c3294 hD8.c3293 hD9.c3305 hB34.c1565 hB34.c1542 hD7.c3244 hD7.c3243 hD7.c3242 hD7.c3241 hD7.c3239 hD7.c3238 hD7.c3236 hD7.c3235 hD11.c3469 hD11.c3462 hD11.c3461 hD8.c3261 hD8.c3257 hD8.c3259 hD8.c3254 hD8.c3253 hD7.c3250 hD8.c3258 hD8.c3256 hD8.c3251 hB35.c1599 hD8.c3252 hD7.c3249 hB37.c1668 hB36.c1642 hD7.c3247 hD7.c3237 hD7.c3234 hB21.c947 hD10.c3424 hB28.c1294 hB28.c1295 hB28.c1296 hB28.c1297 hD10.c3425 hD12.c3637 hD12.c3660 hD7.c3181 hD7.c3184 hD7.c3248 hB17.c768 hD2.c2970 hB29.c1342 hB29.c1345 hB29.c1347 hD12.c3665 hD12.c3666 hD7.c3233 hB20.c916 c3783 hB8.c402 hB17.c776 c3785 hB8.c371 hB19.c875 c3779 c3786 hB0.c15 hB28.c1300 hB0.c17 hD5.c3107 hB28.c1299 hD6.c3139 hB23.c1077 hD5.c3138 hD12.c3624 hD4.c3045 hB22.c1000 hD8.c3291
  have c3788 := r3788 P hB0.c19 hB0.c41 hB0.c42 hB0.c45 c3787 hD7.c3177 hB20.c933 hB16.c732 hD5.c3133 hB1.c50 hB1.c57 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hD9.c3352 hB24.c1097 hD9.c3308 hD9.c3309 hD9.c3311 hD9.c3312 hD9.c3313 hD9.c3314 hD9.c3315 hD9.c3316 hD9.c3317 hD9.c3318 hD9.c3320 hD9.c3307 hD9.c3310 hB25.c1139 hB25.c1128 hD4.c3073 c3779 hD9.c3306 hD4.c3050 hB19.c890 hD9.c3371 hB12.c557
  have c3789 := r3789 P hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB25.c1156 hB1.c57 hB26.c1197 hB25.c1158 hB26.c1178 hB27.c1222 hB26.c1211 hB16.c723 hD9.c3349 hB19.c868 hB19.c867 hB11.c526
  have c3790 := r3790 P hB0.c43 hD10.c3394 hD10.c3385 hD10.c3384 hB0.c42 hB1.c46 hD8.c3280 hD8.c3277 hD8.c3290 hD8.c3287 hD8.c3286 hD8.c3285 hD8.c3284 hD8.c3282 hD8.c3281 hD8.c3279 hD8.c3278 hB16.c727 hD9.c3360 hB20.c912 hB20.c911 hD8.c3276
  have c3791 := r3791 P c3787 hD7.c3177 hB29.c1317 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB20.c933 hB16.c732 hB1.c51 hD9.c3352 hD9.c3308 hD9.c3309 hD9.c3311 hD9.c3312 hD9.c3313 hD9.c3314 hD9.c3315 hD9.c3316 hD9.c3317 hD9.c3318 hD9.c3320 hD9.c3307 hD9.c3310 hB0.c17 hB23.c1077 hB25.c1144 hD5.c3130 c3789 c3790 c3788 hD9.c3306 hD9.c3355
  have c3792 := r3792 P hB0.c19 hB0.c41 hB0.c43 c3787 hD7.c3177 hB22.c1006 hB22.c999 hB0.c42 hB0.c45 hB20.c933 hB16.c732 hB1.c51 hD9.c3352 hB1.c50 hB1.c57 hB1.c46 hD9.c3378 hD9.c3373 hD9.c3372 hD9.c3308 hD9.c3309 hD9.c3311 hD9.c3312 hD9.c3313 hD9.c3314 hD9.c3315 hD9.c3316 hD9.c3317 hD9.c3318 hD9.c3320 hD9.c3307 hD9.c3310 hD8.c3295 hD8.c3292 hD9.c3302 hD8.c3301 hD8.c3300 hD8.c3299 hD8.c3297 hD8.c3296 hD8.c3294 hD8.c3293 hD9.c3305 hD4.c3073 hD4.c3076 hD9.c3306 hD8.c3291 c3790 hB21.c961
  have c3793 := r3793 P hD11.c3476 hB17.c776 hB0.c19 c3787 hD7.c3177 hD5.c3110 hD5.c3105 hB0.c20 hB0.c22 hB0.c27 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB19.c875 hB53.c2412 hB8.c371
  have c3794 := r3794 P hB0.c19 hB0.c41 hB0.c43 c3787 hD7.c3177 hB22.c1006 hB22.c999 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hD9.c3378 hD9.c3373 hD9.c3372 hB24.c1097 hB25.c1139 hB25.c1128 hD8.c3295 hD8.c3292 hD9.c3302 hD8.c3301 hD8.c3300 hD8.c3299 hD8.c3297 hD8.c3296 hD8.c3294 hD8.c3293 hD9.c3305 c3791 hB23.c1078 c3793 hD4.c3073 hD4.c3076 c3792 hD8.c3291 hB16.c725 hD9.c3355 hB19.c890 hD9.c3371 hB12.c557
  have c3795 := r3795 P c3792 hD9.c3356 hB0.c19 hB0.c41 hB0.c42 hB1.c46 hD9.c3305 hD8.c3300 hD9.c3372 hD9.c3373 hD9.c3302 hB0.c45 c3787 hD7.c3177 hD4.c3073 hD8.c3301 hB0.c43 hB22.c999 hB22.c1006 hD8.c3299 hD9.c3378 hD8.c3293 hD8.c3292 hD8.c3296 hD8.c3295 hD8.c3297 hD8.c3294 hD4.c3076 hD8.c3291 c3794 hD5.c3110 hD7.c3180 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB0.c23 hB0.c28 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB33.c1519 hB34.c1565 hB34.c1542 hB0.c6 hB0.c11 hB19.c893 hD12.c3622 hB8.c402
  have c3796 := r3796 P c3792 hB16.c726 c3795 hB0.c13 hD5.c3135 hD5.c3107 hB19.c897
  have c3797 := r3797 P hB0.c19 hB0.c20 hB0.c41 hB0.c22 hB0.c23 hB0.c42 hB0.c27 hB0.c28 hB34.c1542 hB34.c1565 hB0.c45 hB0.c35 hB33.c1519 hB1.c50 hB33.c1505 hB34.c1531 hB1.c57 hB33.c1503 hB8.c405 hB9.c408 hB9.c411 hB9.c414 hB9.c417 hB9.c420 hB9.c423 hB9.c426 hB9.c432 hD5.c3105 c3787 hD7.c3177 hB29.c1321 hD5.c3110 hD7.c3180 c3794 c3796 hD12.c3617 hD12.c3616 hB8.c402 hB17.c771 hD11.c3443 hD7.c3181
  have c3798 := r3798 P c3797 hB0.c7
  have c3799 := r3799 P c3797 c3798 hB52.c2355
  have c3800 := r3800 P c3797 c3798 hB52.c2365
  exact ⟨c3769, c3770, c3771, c3772, c3773, c3774, c3775, c3776, c3777, c3778, c3779, c3780, c3781, c3782, c3783, c3784, c3785, c3786, c3787, c3788, c3789, c3790, c3791, c3792, c3793, c3794, c3795, c3796, c3797, c3798, c3799, c3800⟩
end E827Upper.Ordinary.RUP
