module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3171 (P : Nat → Prop)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c494 : C494 P)
    (c1352 : C1352 P)
    (c470 : C470 P)
    (c488 : C488 P)
    (c2547 : C2547 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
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
    (c2546 : C2546 P)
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
    (c1275 : C1275 P)
    (c1531 : C1531 P)
    (c1274 : C1274 P)
    (c402 : C402 P)
    (c1444 : C1444 P)
    (c3136 : C3136 P)
    (c482 : C482 P)
    (c1271 : C1271 P)
    (c479 : C479 P)
    (c485 : C485 P)
    (c471 : C471 P)
    (c467 : C467 P)
    (c465 : C465 P)
    (c473 : C473 P)
    (c1390 : C1390 P)
    (c2545 : C2545 P)
    (c476 : C476 P)
    (c463 : C463 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c1434 : C1434 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c439 : C439 P)
    (c765 : C765 P)
    (c445 : C445 P)
    (c436 : C436 P)
    (c434 : C434 P)
    (c442 : C442 P)
    (c440 : C440 P)
    (c1273 : C1273 P)
    (c457 : C457 P)
    (c433 : C433 P)
    (c2580 : C2580 P)
    (c464 : C464 P)
    (c1183 : C1183 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
    (c1277 : C1277 P)
    (c2548 : C2548 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c3169 : C3169 P)
    (c2507 : C2507 P)
    (c768 : C768 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c3 : C3 P)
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
    (c1637 : C1637 P)
    (c2839 : C2839 P)
    (c371 : C371 P)
    (c3144 : C3144 P)
    : C3171 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 287 := fun opp => c3002 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : ¬ P 307 := fun opp => c3012 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u6 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u9 : P 13 := Classical.byContradiction fun opp => c22 u8 opp
  have u10 : P 14 := Classical.byContradiction fun opp => c28 u9 opp
  have u11 : ¬ P 314 := fun opp => c494 opp u9 u10 u6 u5 u7
  have u12 : ¬ P 312 := fun opp => c1352 opp u7 u10
  have u13 : ¬ P 298 := fun opp => c470 opp u9 u10 u6 u5 u7
  have u14 : ¬ P 310 := fun opp => c488 opp u9 u10 u6 u5 u7
  have u15 : ¬ P 257 := fun opp => c2547 arg3 opp u7 u10
  have u16 : P 16 := Classical.byContradiction fun opp => c27 u9 opp
  have u17 : P 17 := Classical.byContradiction fun opp => c35 u16 opp
  have u18 : P 12 := Classical.byContradiction fun opp => c23 u8 opp
  have u19 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u20 : P 21 := Classical.byContradiction fun opp => c41 u19 opp
  have u21 : P 23 := Classical.byContradiction fun opp => c42 u20 opp
  have u22 : P 26 := Classical.byContradiction fun opp => c45 u21 opp
  have u23 : P 30 := Classical.byContradiction fun opp => c50 u22 opp
  have u24 : P 31 := Classical.byContradiction fun opp => c57 u23 opp
  have u25 : ¬ P 264 := fun opp => c417 opp arg4 u18 u10 u17 u24
  have u26 : ¬ P 259 := fun opp => c1542 opp u10 u18
  have u27 : ¬ P 271 := fun opp => c1505 opp u17 u18
  have u28 : ¬ P 274 := fun opp => c432 opp arg4 u18 u10 u17 u24
  have u29 : ¬ P 265 := fun opp => c2546 arg3 opp u23 u18
  have u30 : ¬ P 268 := fun opp => c423 opp arg4 u18 u10 u17 u24
  have u31 : ¬ P 267 := fun opp => c1519 opp u17 u10
  have u32 : ¬ P 258 := fun opp => c408 opp arg4 u18 u10 u17 u24
  have u33 : ¬ P 272 := fun opp => c1503 opp u24 u18
  have u34 : ¬ P 262 := fun opp => c414 opp arg4 u18 u10 u17 u24
  have u35 : ¬ P 266 := fun opp => c420 opp arg4 u18 u10 u17 u24
  have u36 : ¬ P 256 := fun opp => c405 opp arg4 u18 u10 u17 u24
  have u37 : ¬ P 255 := fun opp => c1565 opp u10 u18
  have u38 : ¬ P 260 := fun opp => c411 opp arg4 u18 u10 u17 u24
  have u39 : ¬ P 270 := fun opp => c426 opp arg4 u18 u10 u17 u24
  have u40 : ¬ P 261 := fun opp => c1275 arg3 opp u23
  have u41 : ¬ P 263 := fun opp => c1531 opp u17 u18
  have u42 : ¬ P 269 := fun opp => c1274 arg3 opp u23
  have u43 : P 273 := Classical.byContradiction fun opp => c402 u37 u36 u15 u32 u26 u38 u40 u34 u41 u25 u29 u35 u31 u30 u42 u39 u27 u33 opp u28
  have u44 : ¬ P 289 := fun opp => c1444 opp u43 u5
  have u45 : ¬ P 297 := fun opp => c3136 opp u43 u44 u8
  have u46 : ¬ P 306 := fun opp => c482 opp u9 u10 u6 u5 u7
  have u47 : ¬ P 305 := fun opp => c1271 arg3 opp u23
  have u48 : ¬ P 304 := fun opp => c479 opp u9 u10 u6 u5 u7
  have u49 : ¬ P 308 := fun opp => c485 opp u9 u10 u6 u5 u7
  have u50 : ¬ P 299 := fun opp => c471 opp u9 u10 u6 u5 u7
  have u51 : ¬ P 296 := fun opp => c467 opp u9 u10 u6 u5 u7
  have u52 : ¬ P 295 := fun opp => c465 opp u9 u10 u6 u5 u7
  have u53 : ¬ P 300 := fun opp => c473 opp u9 u10 u6 u5 u7
  have u54 : ¬ P 303 := fun opp => c1390 opp u5 u10
  have u55 : ¬ P 309 := fun opp => c2545 arg3 opp u23 u5
  have u56 : ¬ P 302 := fun opp => c476 opp u9 u10 u6 u5 u7
  have u57 : ¬ P 294 := fun opp => c463 opp u8 u18 u6 u1 u2
  have u58 : ¬ P 288 := fun opp => c454 opp u8 u18 u6 u1 u2
  have u59 : ¬ P 286 := fun opp => c451 opp u8 u18 u6 u1 u2
  have u60 : ¬ P 284 := fun opp => c448 opp u8 u18 u6 u1 u2
  have u61 : ¬ P 293 := fun opp => c1434 opp u43 u5
  have u62 : ¬ P 283 := fun opp => c1458 opp u1 u18
  have u63 : ¬ P 291 := fun opp => c1440 opp u1 u18
  have u64 : ¬ P 292 := fun opp => c1438 opp u2 u18
  have u65 : ¬ P 278 := fun opp => c439 opp u8 u18 u6 u1 u2
  have u66 : ¬ P 281 := fun opp => c765 arg3 opp
  have u67 : ¬ P 282 := fun opp => c445 opp u8 u18 u6 u1 u2
  have u68 : ¬ P 276 := fun opp => c436 opp u8 u18 u6 u1 u2
  have u69 : ¬ P 275 := fun opp => c434 opp u8 u18 u6 u1 u2
  have u70 : ¬ P 280 := fun opp => c442 opp u8 u18 u6 u1 u2
  have u71 : ¬ P 279 := fun opp => c440 opp u8 u18 u6 u1 u2
  have u72 : ¬ P 285 := fun opp => c1273 arg3 opp u23
  have u73 : ¬ P 290 := fun opp => c457 opp u8 u18 u6 u1 u2
  have u74 : P 277 := Classical.byContradiction fun opp => c433 u69 u68 opp u65 u71 u70 u66 u67 u62 u60 u72 u59 u0 u58 u44 u73 u63 u64 u61 u57
  have u75 : ¬ P 301 := fun opp => c2580 opp u74 u23 u8
  have u76 : P 313 := Classical.byContradiction fun opp => c464 u52 u51 u45 u13 u50 u53 u75 u56 u54 u48 u47 u46 u3 u49 u55 u14 u4 u12 opp u11
  have u77 : ¬ P 345 := fun opp => c1183 opp u76 arg1
  have u78 : ¬ P 2 := fun opp => c3105 opp arg4
  have u79 : ¬ P 234 := fun opp => c1671 opp u21 u78
  have u80 : ¬ P 225 := fun opp => c1277 arg3 opp u22
  have u81 : ¬ P 229 := fun opp => c2548 arg3 opp u22 u5
  have u82 : P 24 := Classical.byContradiction fun opp => c46 u21 opp
  have u83 : ¬ P 233 := fun opp => c1347 u76 opp u82
  have u84 : ¬ P 8 := fun opp => c3169 opp arg2 u83 u81 u80 u79
  have u85 : ¬ P 349 := fun opp => c2507 opp u43 arg1 u84
  have u86 : ¬ P 245 := fun opp => c768 u76 opp
  have u87 : ¬ P 249 := fun opp => c1492 u43 opp u5
  have u88 : ¬ P 253 := fun opp => c776 u43 opp
  have u89 : ¬ P 1 := fun opp => c3 opp u78
  have u90 : ¬ P 250 := fun opp => c395 opp arg4 u8 u9 u16 u23
  have u91 : ¬ P 246 := fun opp => c389 opp arg4 u8 u9 u16 u23
  have u92 : ¬ P 242 := fun opp => c383 opp arg4 u8 u9 u16 u23
  have u93 : ¬ P 254 := fun opp => c401 opp arg4 u8 u9 u16 u23
  have u94 : ¬ P 238 := fun opp => c377 opp arg4 u8 u9 u16 u23
  have u95 : ¬ P 248 := fun opp => c392 opp arg4 u8 u9 u16 u23
  have u96 : ¬ P 244 := fun opp => c386 opp arg4 u8 u9 u16 u23
  have u97 : ¬ P 240 := fun opp => c380 opp arg4 u8 u9 u16 u23
  have u98 : ¬ P 236 := fun opp => c374 opp arg4 u8 u9 u16 u23
  have u99 : ¬ P 252 := fun opp => c1581 opp u23 u8
  have u100 : ¬ P 243 := fun opp => c1619 opp u16 u8
  have u101 : ¬ P 251 := fun opp => c1583 opp u16 u8
  have u102 : ¬ P 247 := fun opp => c1599 opp u16 u9
  have u103 : ¬ P 235 := fun opp => c1668 opp u9 u8
  have u104 : ¬ P 239 := fun opp => c1642 opp u9 u8
  have u105 : ¬ P 241 := fun opp => c1637 opp arg0 u78
  have u106 : ¬ P 353 := fun opp => c2839 opp arg0 u23 u89 arg2
  have u107 : P 237 := Classical.byContradiction fun opp => c371 u103 u98 opp u94 u104 u97 u105 u92 u100 u96 u86 u91 u102 u95 u87 u90 u101 u99 u88 u93
  exact c3144 u107 u77 u106 u85 u19

private theorem r3172 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c20 : C20 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c838 : C838 P)
    (c2305 : C2305 P)
    (c92 : C92 P)
    : C3172 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : ¬ P 2 := fun opp => c3105 opp arg6
  have u2 : ¬ P 1 := fun opp => c3 opp u1
  have u3 : ¬ P 0 := fun opp => c1 opp u2
  have u4 : ¬ P 55 := fun opp => c2349 opp u3 arg5
  have u5 : ¬ P 59 := fun opp => c2333 opp u3 arg5
  have u6 : ¬ P 56 := fun opp => c2347 opp u1 arg5
  have u7 : ¬ P 60 := fun opp => c2331 opp u1 arg5
  have u8 : P 11 := Classical.byContradiction fun opp => c20 arg6 opp
  have u9 : ¬ P 69 := fun opp => c2303 opp u8 u3
  have u10 : ¬ P 70 := fun opp => c2298 opp u8 u3
  have u11 : P 20 := Classical.byContradiction fun opp => c19 arg6 opp
  have u12 : P 21 := Classical.byContradiction fun opp => c41 u11 opp
  have u13 : ¬ P 61 := fun opp => c2328 opp u12 u1
  have u14 : ¬ P 65 := fun opp => c2316 opp u12 u1
  have u15 : ¬ P 57 := fun opp => c2344 opp u8 u1
  have u16 : ¬ P 73 := fun opp => c2290 opp u8 u1
  have u17 : ¬ P 74 := fun opp => c2285 opp u8 u1
  have u18 : ¬ P 66 := fun opp => c2312 opp u12 u1
  have u19 : ¬ P 58 := fun opp => c2337 opp u8 u1
  have u20 : ¬ P 72 := fun opp => c838 opp arg0
  have u21 : ¬ P 68 := fun opp => c2305 opp arg0 u8
  exact c92 u4 u6 u15 u19 u5 u7 u13 u0 arg3 arg1 u14 u18 arg2 u21 u9 u10 arg4 u20 u16 u17

private theorem r3173 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3014 : C3014 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c2547 : C2547 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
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
    (c2546 : C2546 P)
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
    (c1275 : C1275 P)
    (c1531 : C1531 P)
    (c1274 : C1274 P)
    (c402 : C402 P)
    (c1498 : C1498 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c2607 : C2607 P)
    (c494 : C494 P)
    (c1352 : C1352 P)
    (c470 : C470 P)
    (c488 : C488 P)
    (c1444 : C1444 P)
    (c3136 : C3136 P)
    (c482 : C482 P)
    (c1271 : C1271 P)
    (c479 : C479 P)
    (c485 : C485 P)
    (c471 : C471 P)
    (c467 : C467 P)
    (c465 : C465 P)
    (c473 : C473 P)
    (c1390 : C1390 P)
    (c2545 : C2545 P)
    (c476 : C476 P)
    (c463 : C463 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c1434 : C1434 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c439 : C439 P)
    (c765 : C765 P)
    (c445 : C445 P)
    (c436 : C436 P)
    (c434 : C434 P)
    (c442 : C442 P)
    (c440 : C440 P)
    (c1273 : C1273 P)
    (c457 : C457 P)
    (c433 : C433 P)
    (c2580 : C2580 P)
    (c464 : C464 P)
    (c3064 : C3064 P)
    (c2606 : C2606 P)
    (c2487 : C2487 P)
    (c768 : C768 P)
    (c3164 : C3164 P)
    (c1671 : C1671 P)
    (c1277 : C1277 P)
    (c2548 : C2548 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c3169 : C3169 P)
    (c3168 : C3168 P)
    (c3172 : C3172 P)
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
    (c2604 : C2604 P)
    (c2605 : C2605 P)
    (c1497 : C1497 P)
    (c1078 : C1078 P)
    (c1500 : C1500 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2970 : C2970 P)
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
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c626 : C626 P)
    (c620 : C620 P)
    (c643 : C643 P)
    (c640 : C640 P)
    (c637 : C637 P)
    (c634 : C634 P)
    (c631 : C631 P)
    (c628 : C628 P)
    (c625 : C625 P)
    (c622 : C622 P)
    (c649 : C649 P)
    (c2436 : C2436 P)
    (c2484 : C2484 P)
    (c3045 : C3045 P)
    (c3171 : C3171 P)
    (c61 : C61 P)
    (c3170 : C3170 P)
    (c2447 : C2447 P)
    (c2451 : C2451 P)
    (c619 : C619 P)
    : C3173 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : ¬ P 287 := fun opp => c3002 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u5 : ¬ P 307 := fun opp => c3012 opp
  have u6 : ¬ P 311 := fun opp => c3011 opp
  have u7 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u10 : ¬ P 407 := fun opp => c3014 opp
  have u11 : P 11 := Classical.byContradiction fun opp => c20 arg5 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u11 opp
  have u13 : P 14 := Classical.byContradiction fun opp => c28 u12 opp
  have u14 : ¬ P 257 := fun opp => c2547 arg4 opp u9 u13
  have u15 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u16 : P 17 := Classical.byContradiction fun opp => c35 u15 opp
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u11 opp
  have u18 : P 20 := Classical.byContradiction fun opp => c19 arg5 opp
  have u19 : P 21 := Classical.byContradiction fun opp => c41 u18 opp
  have u20 : P 23 := Classical.byContradiction fun opp => c42 u19 opp
  have u21 : P 26 := Classical.byContradiction fun opp => c45 u20 opp
  have u22 : P 30 := Classical.byContradiction fun opp => c50 u21 opp
  have u23 : P 31 := Classical.byContradiction fun opp => c57 u22 opp
  have u24 : ¬ P 264 := fun opp => c417 opp arg5 u17 u13 u16 u23
  have u25 : ¬ P 259 := fun opp => c1542 opp u13 u17
  have u26 : ¬ P 271 := fun opp => c1505 opp u16 u17
  have u27 : ¬ P 274 := fun opp => c432 opp arg5 u17 u13 u16 u23
  have u28 : ¬ P 265 := fun opp => c2546 arg4 opp u22 u17
  have u29 : ¬ P 268 := fun opp => c423 opp arg5 u17 u13 u16 u23
  have u30 : ¬ P 267 := fun opp => c1519 opp u16 u13
  have u31 : ¬ P 258 := fun opp => c408 opp arg5 u17 u13 u16 u23
  have u32 : ¬ P 272 := fun opp => c1503 opp u23 u17
  have u33 : ¬ P 262 := fun opp => c414 opp arg5 u17 u13 u16 u23
  have u34 : ¬ P 266 := fun opp => c420 opp arg5 u17 u13 u16 u23
  have u35 : ¬ P 256 := fun opp => c405 opp arg5 u17 u13 u16 u23
  have u36 : ¬ P 255 := fun opp => c1565 opp u13 u17
  have u37 : ¬ P 260 := fun opp => c411 opp arg5 u17 u13 u16 u23
  have u38 : ¬ P 270 := fun opp => c426 opp arg5 u17 u13 u16 u23
  have u39 : ¬ P 261 := fun opp => c1275 arg4 opp u22
  have u40 : ¬ P 263 := fun opp => c1531 opp u16 u17
  have u41 : ¬ P 269 := fun opp => c1274 arg4 opp u22
  have u42 : P 273 := Classical.byContradiction fun opp => c402 u36 u35 u14 u31 u25 u37 u39 u33 u40 u24 u28 u34 u30 u29 u41 u38 u26 u32 opp u27
  have u43 : ¬ P 71 := fun opp => c1498 u42 opp arg1
  have u44 : ¬ P 2 := fun opp => c3105 opp arg5
  have u45 : ¬ P 1 := fun opp => c3 opp u44
  have u46 : ¬ P 63 := fun opp => c2607 u42 opp u45 arg1
  have u47 : ¬ P 314 := fun opp => c494 opp u12 u13 u8 u7 u9
  have u48 : ¬ P 312 := fun opp => c1352 opp u9 u13
  have u49 : ¬ P 298 := fun opp => c470 opp u12 u13 u8 u7 u9
  have u50 : ¬ P 310 := fun opp => c488 opp u12 u13 u8 u7 u9
  have u51 : ¬ P 289 := fun opp => c1444 opp u42 u7
  have u52 : ¬ P 297 := fun opp => c3136 opp u42 u51 u11
  have u53 : ¬ P 306 := fun opp => c482 opp u12 u13 u8 u7 u9
  have u54 : ¬ P 305 := fun opp => c1271 arg4 opp u22
  have u55 : ¬ P 304 := fun opp => c479 opp u12 u13 u8 u7 u9
  have u56 : ¬ P 308 := fun opp => c485 opp u12 u13 u8 u7 u9
  have u57 : ¬ P 299 := fun opp => c471 opp u12 u13 u8 u7 u9
  have u58 : ¬ P 296 := fun opp => c467 opp u12 u13 u8 u7 u9
  have u59 : ¬ P 295 := fun opp => c465 opp u12 u13 u8 u7 u9
  have u60 : ¬ P 300 := fun opp => c473 opp u12 u13 u8 u7 u9
  have u61 : ¬ P 303 := fun opp => c1390 opp u7 u13
  have u62 : ¬ P 309 := fun opp => c2545 arg4 opp u22 u7
  have u63 : ¬ P 302 := fun opp => c476 opp u12 u13 u8 u7 u9
  have u64 : ¬ P 294 := fun opp => c463 opp u11 u17 u8 u3 u4
  have u65 : ¬ P 288 := fun opp => c454 opp u11 u17 u8 u3 u4
  have u66 : ¬ P 286 := fun opp => c451 opp u11 u17 u8 u3 u4
  have u67 : ¬ P 284 := fun opp => c448 opp u11 u17 u8 u3 u4
  have u68 : ¬ P 293 := fun opp => c1434 opp u42 u7
  have u69 : ¬ P 283 := fun opp => c1458 opp u3 u17
  have u70 : ¬ P 291 := fun opp => c1440 opp u3 u17
  have u71 : ¬ P 292 := fun opp => c1438 opp u4 u17
  have u72 : ¬ P 278 := fun opp => c439 opp u11 u17 u8 u3 u4
  have u73 : ¬ P 281 := fun opp => c765 arg4 opp
  have u74 : ¬ P 282 := fun opp => c445 opp u11 u17 u8 u3 u4
  have u75 : ¬ P 276 := fun opp => c436 opp u11 u17 u8 u3 u4
  have u76 : ¬ P 275 := fun opp => c434 opp u11 u17 u8 u3 u4
  have u77 : ¬ P 280 := fun opp => c442 opp u11 u17 u8 u3 u4
  have u78 : ¬ P 279 := fun opp => c440 opp u11 u17 u8 u3 u4
  have u79 : ¬ P 285 := fun opp => c1273 arg4 opp u22
  have u80 : ¬ P 290 := fun opp => c457 opp u11 u17 u8 u3 u4
  have u81 : P 277 := Classical.byContradiction fun opp => c433 u76 u75 opp u72 u78 u77 u73 u74 u69 u67 u79 u66 u2 u65 u51 u80 u70 u71 u68 u64
  have u82 : ¬ P 301 := fun opp => c2580 opp u81 u22 u11
  have u83 : P 313 := Classical.byContradiction fun opp => c464 u59 u58 u52 u49 u57 u60 u82 u63 u61 u55 u54 u53 u5 u56 u62 u50 u6 u48 opp u47
  have u84 : ¬ P 4 := fun opp => c3064 u83 opp
  have u85 : ¬ P 67 := fun opp => c2606 u42 opp u84 arg1
  have u86 : ¬ P 357 := fun opp => c2487 opp arg4 u9 u13
  have u87 : ¬ P 245 := fun opp => c768 u83 opp
  have u88 : ¬ P 47 := fun opp => c3164 opp arg3 arg4 arg5
  have u89 : ¬ P 234 := fun opp => c1671 opp u20 u44
  have u90 : ¬ P 225 := fun opp => c1277 arg4 opp u21
  have u91 : ¬ P 229 := fun opp => c2548 arg4 opp u21 u7
  have u92 : P 24 := Classical.byContradiction fun opp => c46 u20 opp
  have u93 : ¬ P 233 := fun opp => c1347 u83 opp u92
  have u94 : ¬ P 8 := fun opp => c3169 opp arg1 u93 u91 u90 u89
  have u95 : ¬ P 64 := fun opp => c3168 u94 opp arg1 arg2 u88 u84 u87 u81 u42 u86 arg5
  have u96 : ¬ P 52 := fun opp => c3172 opp u95 u85 u46 u43 arg3 arg5
  have u97 : ¬ P 6 := fun opp => c13 opp u94
  have u98 : ¬ P 3 := fun opp => c6 opp u97
  have u99 : ¬ P 77 := fun opp => c2276 opp u17 u98
  have u100 : ¬ P 78 := fun opp => c2269 opp u17 u98
  have u101 : P 22 := Classical.byContradiction fun opp => c43 u19 opp
  have u102 : ¬ P 82 := fun opp => c2256 opp u101 u98
  have u103 : ¬ P 93 := fun opp => c2211 opp u101 u97
  have u104 : ¬ P 0 := fun opp => c1 opp u45
  have u105 : ¬ P 75 := fun opp => c2281 opp u104 u97
  have u106 : ¬ P 79 := fun opp => c2265 opp u104 u97
  have u107 : ¬ P 76 := fun opp => c2279 opp u98 u97
  have u108 : ¬ P 80 := fun opp => c2263 opp u98 u97
  have u109 : ¬ P 87 := fun opp => c2604 u42 opp u84 u94
  have u110 : ¬ P 83 := fun opp => c2605 u42 opp u45 u94
  have u111 : ¬ P 91 := fun opp => c1497 u42 opp u94
  have u112 : ¬ P 373 := fun opp => c1078 opp u42 u94
  have u113 : ¬ P 51 := fun opp => c1500 u42 opp arg1
  have u114 : ¬ P 35 := fun opp => c2393 opp u104 u84
  have u115 : ¬ P 39 := fun opp => c2385 opp u104 u84
  have u116 : ¬ P 36 := fun opp => c2391 opp u45 u84
  have u117 : ¬ P 40 := fun opp => c2383 opp u45 u84
  have u118 : ¬ P 413 := fun opp => c2970 u83 opp
  have u119 : ¬ P 49 := fun opp => c2362 opp arg5 u104
  have u120 : ¬ P 50 := fun opp => c2359 opp arg5 u104
  have u121 : ¬ P 37 := fun opp => c2388 opp arg5 u45
  have u122 : ¬ P 38 := fun opp => c2386 opp arg5 u45
  have u123 : ¬ P 53 := fun opp => c2353 opp arg5 u45
  have u124 : ¬ P 54 := fun opp => c2351 opp arg5 u45
  have u125 : ¬ P 41 := fun opp => c2380 opp u18 u45
  have u126 : ¬ P 42 := fun opp => c2378 opp u18 u45
  have u127 : ¬ P 45 := fun opp => c2371 opp u18 u45
  have u128 : ¬ P 46 := fun opp => c2368 opp u18 u45
  have u129 : ¬ P 403 := fun opp => c997 opp u1 u92
  have u130 : ¬ P 411 := fun opp => c976 opp u1 u92
  have u131 : ¬ P 412 := fun opp => c975 opp u9 u92
  have u132 : ¬ P 399 := fun opp => c626 opp u20 u92 u0 u1 u9
  have u133 : ¬ P 395 := fun opp => c620 opp u20 u92 u0 u1 u9
  have u134 : ¬ P 410 := fun opp => c643 opp u20 u92 u0 u1 u9
  have u135 : ¬ P 408 := fun opp => c640 opp u20 u92 u0 u1 u9
  have u136 : ¬ P 406 := fun opp => c637 opp u20 u92 u0 u1 u9
  have u137 : ¬ P 404 := fun opp => c634 opp u20 u92 u0 u1 u9
  have u138 : ¬ P 402 := fun opp => c631 opp u20 u92 u0 u1 u9
  have u139 : ¬ P 400 := fun opp => c628 opp u20 u92 u0 u1 u9
  have u140 : ¬ P 398 := fun opp => c625 opp u20 u92 u0 u1 u9
  have u141 : ¬ P 396 := fun opp => c622 opp u20 u92 u0 u1 u9
  have u142 : ¬ P 414 := fun opp => c649 opp u20 u92 u0 u1 u9
  have u143 : ¬ P 409 := fun opp => c2436 opp u83 u9 arg0
  have u144 : ¬ P 361 := fun opp => c2484 opp arg4 arg0 u94
  have u145 : ¬ P 405 := fun opp => c3045 opp u112 u144 u86 u18 u19
  have u146 : ¬ P 43 := fun opp => c3171 opp arg0 arg1 arg4 arg5
  have u147 : P 48 := Classical.byContradiction fun opp => c61 u114 u116 u121 u122 u115 u117 u125 u126 u146 arg2 u127 u128 u88 opp u119 u120 u113 u96 u123 u124
  have u148 : P 84 := Classical.byContradiction fun opp => c3170 u147 opp u99 u100 u102 u103 u105 u106 u107 u108 u95 u109 u110 u111 u85 u46 u43 arg3 arg5
  have u149 : ¬ P 401 := fun opp => c2447 opp u148 u12 arg5
  have u150 : ¬ P 397 := fun opp => c2451 opp u148 u147 u11
  exact c619 u133 u141 u150 u140 u132 u139 u149 u138 u129 u137 u145 u136 u10 u135 u143 u134 u130 u131 u118 u142

private theorem r3174 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3009 : C3009 P)
    (c3037 : C3037 P)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c2943 : C2943 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c20 : C20 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c22 : C22 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c42 : C42 P)
    (c2186 : C2186 P)
    (c2312 : C2312 P)
    (c2034 : C2034 P)
    (c2032 : C2032 P)
    (c2018 : C2018 P)
    (c2014 : C2014 P)
    (c2337 : C2337 P)
    (c45 : C45 P)
    (c821 : C821 P)
    (c2002 : C2002 P)
    (c2171 : C2171 P)
    (c2306 : C2306 P)
    (c3170 : C3170 P)
    (c92 : C92 P)
    (c2036 : C2036 P)
    (c2771 : C2771 P)
    (c2021 : C2021 P)
    (c2963 : C2963 P)
    (c2005 : C2005 P)
    (c2039 : C2039 P)
    (c2749 : C2749 P)
    (c216 : C216 P)
    : C3174 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : ¬ P 62 := fun opp => c3037 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u6 : ¬ P 2 := fun opp => c3105 opp arg30
  have u7 : ¬ P 1 := fun opp => c3 opp u6
  have u8 : ¬ P 95 := fun opp => c2199 opp u7 arg28
  have u9 : ¬ P 99 := fun opp => c2191 opp u7 arg28
  have u10 : ¬ P 0 := fun opp => c1 opp u7
  have u11 : ¬ P 55 := fun opp => c2349 opp u10 arg29
  have u12 : ¬ P 59 := fun opp => c2333 opp u10 arg29
  have u13 : ¬ P 56 := fun opp => c2347 opp u6 arg29
  have u14 : ¬ P 60 := fun opp => c2331 opp u6 arg29
  have u15 : P 11 := Classical.byContradiction fun opp => c20 arg30 opp
  have u16 : ¬ P 69 := fun opp => c2303 opp u15 u10
  have u17 : ¬ P 70 := fun opp => c2298 opp u15 u10
  have u18 : P 20 := Classical.byContradiction fun opp => c19 arg30 opp
  have u19 : P 21 := Classical.byContradiction fun opp => c41 u18 opp
  have u20 : ¬ P 61 := fun opp => c2328 opp u19 u6
  have u21 : ¬ P 65 := fun opp => c2316 opp u19 u6
  have u22 : P 13 := Classical.byContradiction fun opp => c22 u15 opp
  have u23 : ¬ P 97 := fun opp => c2197 opp u22 u6
  have u24 : ¬ P 98 := fun opp => c2193 opp u22 u6
  have u25 : ¬ P 57 := fun opp => c2344 opp u15 u6
  have u26 : ¬ P 73 := fun opp => c2290 opp u15 u6
  have u27 : ¬ P 74 := fun opp => c2285 opp u15 u6
  have u28 : P 23 := Classical.byContradiction fun opp => c42 u19 opp
  have u29 : ¬ P 102 := fun opp => c2186 opp u28 u6
  have u30 : ¬ P 66 := fun opp => c2312 opp u19 u6
  have u31 : ¬ P 145 := fun opp => c2034 opp u0 u6
  have u32 : ¬ P 146 := fun opp => c2032 opp u0 u6
  have u33 : ¬ P 149 := fun opp => c2018 opp u0 u6
  have u34 : ¬ P 150 := fun opp => c2014 opp u0 u6
  have u35 : ¬ P 58 := fun opp => c2337 opp u15 u6
  have u36 : P 26 := Classical.byContradiction fun opp => c45 u28 opp
  have u37 : ¬ P 112 := fun opp => c821 opp arg0
  have u38 : ¬ P 152 := fun opp => c2002 opp arg0 u1
  have u39 : ¬ P 108 := fun opp => c2171 opp arg0 u22
  have u40 : ¬ P 68 := fun opp => c2306 opp arg0 u36
  have u41 : P 84 := Classical.byContradiction fun opp => c3170 arg0 opp arg6 arg7 arg8 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg23 arg24 arg25 arg26 arg27 arg29 arg30
  have u42 : P 72 := Classical.byContradiction fun opp => c92 u11 u13 u25 u35 u12 u14 u20 u2 arg26 arg20 u21 u30 arg25 u40 u16 u17 arg27 opp u26 u27
  have u43 : ¬ P 144 := fun opp => c2036 opp u41 u15
  have u44 : ¬ P 104 := fun opp => c2771 opp u41 u3 arg30
  have u45 : ¬ P 148 := fun opp => c2021 opp u42 u4
  have u46 : P 103 := Classical.byContradiction fun opp => c2963 u28 u8 u9 u44 arg1 opp arg22 u39 u37 arg28 u6 u29 u23 u24
  have u47 : ¬ P 151 := fun opp => c2005 opp u46 u7
  have u48 : ¬ P 143 := fun opp => c2039 opp u46 u5
  have u49 : ¬ P 147 := fun opp => c2749 opp u46 u5 u6
  exact c216 arg4 arg2 arg13 arg14 arg5 arg3 arg9 arg10 u48 u43 u31 u32 u49 u45 u33 u34 u47 u38 arg11 arg12

private theorem r3175 (P : Nat → Prop)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c2943 : C2943 P)
    (c2999 : C2999 P)
    (c3000 : C3000 P)
    (c3037 : C3037 P)
    (c3164 : C3164 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c494 : C494 P)
    (c1352 : C1352 P)
    (c470 : C470 P)
    (c488 : C488 P)
    (c2547 : C2547 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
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
    (c2546 : C2546 P)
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
    (c1275 : C1275 P)
    (c1531 : C1531 P)
    (c1274 : C1274 P)
    (c402 : C402 P)
    (c1444 : C1444 P)
    (c3136 : C3136 P)
    (c482 : C482 P)
    (c1271 : C1271 P)
    (c479 : C479 P)
    (c485 : C485 P)
    (c471 : C471 P)
    (c467 : C467 P)
    (c465 : C465 P)
    (c473 : C473 P)
    (c1390 : C1390 P)
    (c2545 : C2545 P)
    (c476 : C476 P)
    (c463 : C463 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c1434 : C1434 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c439 : C439 P)
    (c765 : C765 P)
    (c445 : C445 P)
    (c436 : C436 P)
    (c434 : C434 P)
    (c442 : C442 P)
    (c440 : C440 P)
    (c1273 : C1273 P)
    (c457 : C457 P)
    (c433 : C433 P)
    (c2580 : C2580 P)
    (c464 : C464 P)
    (c3064 : C3064 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c768 : C768 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c2548 : C2548 P)
    (c2487 : C2487 P)
    (c1277 : C1277 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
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
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c1671 : C1671 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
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
    (c43 : C43 P)
    (c1498 : C1498 P)
    (c1500 : C1500 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c3169 : C3169 P)
    (c13 : C13 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2550 : C2550 P)
    (c2604 : C2604 P)
    (c3168 : C3168 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c2052 : C2052 P)
    (c2056 : C2056 P)
    (c1993 : C1993 P)
    (c1997 : C1997 P)
    (c2043 : C2043 P)
    (c2046 : C2046 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c3172 : C3172 P)
    (c3173 : C3173 P)
    (c2049 : C2049 P)
    (c2059 : C2059 P)
    (c2048 : C2048 P)
    (c2058 : C2058 P)
    (c1349 : C1349 P)
    (c3174 : C3174 P)
    (c61 : C61 P)
    (c1637 : C1637 P)
    (c2516 : C2516 P)
    (c2839 : C2839 P)
    (c371 : C371 P)
    (c3144 : C3144 P)
    (c1189 : C1189 P)
    (c2525 : C2525 P)
    (c92 : C92 P)
    : C3175 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 287 := fun opp => c3002 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : ¬ P 307 := fun opp => c3012 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u6 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u7 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u8 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u9 : ¬ P 62 := fun opp => c3037 opp
  have u10 : ¬ P 47 := fun opp => c3164 opp arg2 arg3 arg4
  have u11 : ¬ P 2 := fun opp => c3105 opp arg4
  have u12 : ¬ P 1 := fun opp => c3 opp u11
  have u13 : ¬ P 0 := fun opp => c1 opp u12
  have u14 : ¬ P 55 := fun opp => c2349 opp u13 arg2
  have u15 : ¬ P 59 := fun opp => c2333 opp u13 arg2
  have u16 : ¬ P 56 := fun opp => c2347 opp u11 arg2
  have u17 : ¬ P 60 := fun opp => c2331 opp u11 arg2
  have u18 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u19 : P 13 := Classical.byContradiction fun opp => c22 u18 opp
  have u20 : P 14 := Classical.byContradiction fun opp => c28 u19 opp
  have u21 : ¬ P 314 := fun opp => c494 opp u19 u20 u7 u5 u6
  have u22 : ¬ P 312 := fun opp => c1352 opp u6 u20
  have u23 : ¬ P 298 := fun opp => c470 opp u19 u20 u7 u5 u6
  have u24 : ¬ P 310 := fun opp => c488 opp u19 u20 u7 u5 u6
  have u25 : ¬ P 257 := fun opp => c2547 arg3 opp u6 u20
  have u26 : P 16 := Classical.byContradiction fun opp => c27 u19 opp
  have u27 : P 17 := Classical.byContradiction fun opp => c35 u26 opp
  have u28 : P 12 := Classical.byContradiction fun opp => c23 u18 opp
  have u29 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u30 : P 21 := Classical.byContradiction fun opp => c41 u29 opp
  have u31 : P 23 := Classical.byContradiction fun opp => c42 u30 opp
  have u32 : P 26 := Classical.byContradiction fun opp => c45 u31 opp
  have u33 : P 30 := Classical.byContradiction fun opp => c50 u32 opp
  have u34 : P 31 := Classical.byContradiction fun opp => c57 u33 opp
  have u35 : ¬ P 264 := fun opp => c417 opp arg4 u28 u20 u27 u34
  have u36 : ¬ P 259 := fun opp => c1542 opp u20 u28
  have u37 : ¬ P 271 := fun opp => c1505 opp u27 u28
  have u38 : ¬ P 274 := fun opp => c432 opp arg4 u28 u20 u27 u34
  have u39 : ¬ P 265 := fun opp => c2546 arg3 opp u33 u28
  have u40 : ¬ P 268 := fun opp => c423 opp arg4 u28 u20 u27 u34
  have u41 : ¬ P 267 := fun opp => c1519 opp u27 u20
  have u42 : ¬ P 258 := fun opp => c408 opp arg4 u28 u20 u27 u34
  have u43 : ¬ P 272 := fun opp => c1503 opp u34 u28
  have u44 : ¬ P 262 := fun opp => c414 opp arg4 u28 u20 u27 u34
  have u45 : ¬ P 266 := fun opp => c420 opp arg4 u28 u20 u27 u34
  have u46 : ¬ P 256 := fun opp => c405 opp arg4 u28 u20 u27 u34
  have u47 : ¬ P 255 := fun opp => c1565 opp u20 u28
  have u48 : ¬ P 260 := fun opp => c411 opp arg4 u28 u20 u27 u34
  have u49 : ¬ P 270 := fun opp => c426 opp arg4 u28 u20 u27 u34
  have u50 : ¬ P 261 := fun opp => c1275 arg3 opp u33
  have u51 : ¬ P 263 := fun opp => c1531 opp u27 u28
  have u52 : ¬ P 269 := fun opp => c1274 arg3 opp u33
  have u53 : P 273 := Classical.byContradiction fun opp => c402 u47 u46 u25 u42 u36 u48 u50 u44 u51 u35 u39 u45 u41 u40 u52 u49 u37 u43 opp u38
  have u54 : ¬ P 289 := fun opp => c1444 opp u53 u5
  have u55 : ¬ P 297 := fun opp => c3136 opp u53 u54 u18
  have u56 : ¬ P 306 := fun opp => c482 opp u19 u20 u7 u5 u6
  have u57 : ¬ P 305 := fun opp => c1271 arg3 opp u33
  have u58 : ¬ P 304 := fun opp => c479 opp u19 u20 u7 u5 u6
  have u59 : ¬ P 308 := fun opp => c485 opp u19 u20 u7 u5 u6
  have u60 : ¬ P 299 := fun opp => c471 opp u19 u20 u7 u5 u6
  have u61 : ¬ P 296 := fun opp => c467 opp u19 u20 u7 u5 u6
  have u62 : ¬ P 295 := fun opp => c465 opp u19 u20 u7 u5 u6
  have u63 : ¬ P 300 := fun opp => c473 opp u19 u20 u7 u5 u6
  have u64 : ¬ P 303 := fun opp => c1390 opp u5 u20
  have u65 : ¬ P 309 := fun opp => c2545 arg3 opp u33 u5
  have u66 : ¬ P 302 := fun opp => c476 opp u19 u20 u7 u5 u6
  have u67 : ¬ P 294 := fun opp => c463 opp u18 u28 u7 u1 u2
  have u68 : ¬ P 288 := fun opp => c454 opp u18 u28 u7 u1 u2
  have u69 : ¬ P 286 := fun opp => c451 opp u18 u28 u7 u1 u2
  have u70 : ¬ P 284 := fun opp => c448 opp u18 u28 u7 u1 u2
  have u71 : ¬ P 293 := fun opp => c1434 opp u53 u5
  have u72 : ¬ P 283 := fun opp => c1458 opp u1 u28
  have u73 : ¬ P 291 := fun opp => c1440 opp u1 u28
  have u74 : ¬ P 292 := fun opp => c1438 opp u2 u28
  have u75 : ¬ P 278 := fun opp => c439 opp u18 u28 u7 u1 u2
  have u76 : ¬ P 281 := fun opp => c765 arg3 opp
  have u77 : ¬ P 282 := fun opp => c445 opp u18 u28 u7 u1 u2
  have u78 : ¬ P 276 := fun opp => c436 opp u18 u28 u7 u1 u2
  have u79 : ¬ P 275 := fun opp => c434 opp u18 u28 u7 u1 u2
  have u80 : ¬ P 280 := fun opp => c442 opp u18 u28 u7 u1 u2
  have u81 : ¬ P 279 := fun opp => c440 opp u18 u28 u7 u1 u2
  have u82 : ¬ P 285 := fun opp => c1273 arg3 opp u33
  have u83 : ¬ P 290 := fun opp => c457 opp u18 u28 u7 u1 u2
  have u84 : P 277 := Classical.byContradiction fun opp => c433 u79 u78 opp u75 u81 u80 u76 u77 u72 u70 u82 u69 u0 u68 u54 u83 u73 u74 u71 u67
  have u85 : ¬ P 301 := fun opp => c2580 opp u84 u33 u18
  have u86 : P 313 := Classical.byContradiction fun opp => c464 u62 u61 u55 u23 u60 u63 u85 u66 u64 u58 u57 u56 u3 u59 u65 u24 u4 u22 opp u21
  have u87 : ¬ P 4 := fun opp => c3064 u86 opp
  have u88 : ¬ P 35 := fun opp => c2393 opp u13 u87
  have u89 : ¬ P 39 := fun opp => c2385 opp u13 u87
  have u90 : ¬ P 36 := fun opp => c2391 opp u12 u87
  have u91 : ¬ P 40 := fun opp => c2383 opp u12 u87
  have u92 : P 24 := Classical.byContradiction fun opp => c46 u31 opp
  have u93 : ¬ P 233 := fun opp => c1347 u86 opp u92
  have u94 : ¬ P 245 := fun opp => c768 u86 opp
  have u95 : ¬ P 249 := fun opp => c1492 u53 opp u5
  have u96 : ¬ P 253 := fun opp => c776 u53 opp
  have u97 : ¬ P 229 := fun opp => c2548 arg3 opp u32 u5
  have u98 : ¬ P 357 := fun opp => c2487 opp arg3 u6 u20
  have u99 : ¬ P 225 := fun opp => c1277 arg3 opp u32
  have u100 : ¬ P 69 := fun opp => c2303 opp u18 u13
  have u101 : ¬ P 70 := fun opp => c2298 opp u18 u13
  have u102 : ¬ P 49 := fun opp => c2362 opp arg4 u13
  have u103 : ¬ P 50 := fun opp => c2359 opp arg4 u13
  have u104 : ¬ P 37 := fun opp => c2388 opp arg4 u12
  have u105 : ¬ P 38 := fun opp => c2386 opp arg4 u12
  have u106 : ¬ P 53 := fun opp => c2353 opp arg4 u12
  have u107 : ¬ P 54 := fun opp => c2351 opp arg4 u12
  have u108 : ¬ P 41 := fun opp => c2380 opp u29 u12
  have u109 : ¬ P 42 := fun opp => c2378 opp u29 u12
  have u110 : ¬ P 45 := fun opp => c2371 opp u29 u12
  have u111 : ¬ P 46 := fun opp => c2368 opp u29 u12
  have u112 : ¬ P 61 := fun opp => c2328 opp u30 u11
  have u113 : ¬ P 65 := fun opp => c2316 opp u30 u11
  have u114 : ¬ P 57 := fun opp => c2344 opp u18 u11
  have u115 : ¬ P 73 := fun opp => c2290 opp u18 u11
  have u116 : ¬ P 74 := fun opp => c2285 opp u18 u11
  have u117 : ¬ P 234 := fun opp => c1671 opp u31 u11
  have u118 : ¬ P 66 := fun opp => c2312 opp u30 u11
  have u119 : ¬ P 58 := fun opp => c2337 opp u18 u11
  have u120 : ¬ P 250 := fun opp => c395 opp arg4 u18 u19 u26 u33
  have u121 : ¬ P 246 := fun opp => c389 opp arg4 u18 u19 u26 u33
  have u122 : ¬ P 242 := fun opp => c383 opp arg4 u18 u19 u26 u33
  have u123 : ¬ P 254 := fun opp => c401 opp arg4 u18 u19 u26 u33
  have u124 : ¬ P 238 := fun opp => c377 opp arg4 u18 u19 u26 u33
  have u125 : ¬ P 248 := fun opp => c392 opp arg4 u18 u19 u26 u33
  have u126 : ¬ P 244 := fun opp => c386 opp arg4 u18 u19 u26 u33
  have u127 : ¬ P 240 := fun opp => c380 opp arg4 u18 u19 u26 u33
  have u128 : ¬ P 236 := fun opp => c374 opp arg4 u18 u19 u26 u33
  have u129 : ¬ P 252 := fun opp => c1581 opp u33 u18
  have u130 : ¬ P 243 := fun opp => c1619 opp u26 u18
  have u131 : ¬ P 251 := fun opp => c1583 opp u26 u18
  have u132 : ¬ P 247 := fun opp => c1599 opp u26 u19
  have u133 : ¬ P 235 := fun opp => c1668 opp u19 u18
  have u134 : ¬ P 239 := fun opp => c1642 opp u19 u18
  have u135 : P 22 := Classical.byContradiction fun opp => c43 u30 opp
  have u136 : ¬ P 71 := fun opp => c1498 u53 opp arg0
  have u137 : ¬ P 51 := fun opp => c1500 u53 opp arg0
  have u138 : ¬ P 63 := fun opp => c2607 u53 opp u12 arg0
  have u139 : ¬ P 67 := fun opp => c2606 u53 opp u87 arg0
  have u140 : ¬ P 8 := fun opp => c3169 opp arg0 u93 u97 u99 u117
  have u141 : ¬ P 6 := fun opp => c13 opp u140
  have u142 : ¬ P 91 := fun opp => c1497 u53 opp u140
  have u143 : ¬ P 83 := fun opp => c2605 u53 opp u12 u140
  have u144 : ¬ P 107 := fun opp => c2550 arg3 opp u33 u140
  have u145 : ¬ P 87 := fun opp => c2604 u53 opp u87 u140
  have u146 : ¬ P 64 := fun opp => c3168 u140 opp arg0 arg1 u10 u87 u94 u84 u53 u98 arg4
  have u147 : ¬ P 3 := fun opp => c6 opp u141
  have u148 : ¬ P 80 := fun opp => c2263 opp u147 u141
  have u149 : ¬ P 76 := fun opp => c2279 opp u147 u141
  have u150 : ¬ P 79 := fun opp => c2265 opp u13 u141
  have u151 : ¬ P 75 := fun opp => c2281 opp u13 u141
  have u152 : ¬ P 93 := fun opp => c2211 opp u135 u141
  have u153 : ¬ P 138 := fun opp => c2052 opp u7 u147
  have u154 : ¬ P 137 := fun opp => c2056 opp u7 u147
  have u155 : ¬ P 154 := fun opp => c1993 opp u7 u147
  have u156 : ¬ P 153 := fun opp => c1997 opp u7 u147
  have u157 : ¬ P 142 := fun opp => c2043 opp u8 u147
  have u158 : ¬ P 141 := fun opp => c2046 opp u8 u147
  have u159 : ¬ P 82 := fun opp => c2256 opp u135 u147
  have u160 : ¬ P 78 := fun opp => c2269 opp u28 u147
  have u161 : ¬ P 77 := fun opp => c2276 opp u28 u147
  have u162 : ¬ P 52 := fun opp => c3172 opp u146 u139 u138 u136 arg2 arg4
  have u163 : ¬ P 9 := fun opp => c3173 opp arg0 arg1 arg2 arg3 arg4
  have u164 : ¬ P 139 := fun opp => c2049 opp u11 u163
  have u165 : ¬ P 135 := fun opp => c2059 opp u11 u163
  have u166 : ¬ P 140 := fun opp => c2048 opp u147 u163
  have u167 : ¬ P 136 := fun opp => c2058 opp u147 u163
  have u168 : ¬ P 111 := fun opp => c1349 u86 opp u163
  have u169 : ¬ P 48 := fun opp => c3174 opp u168 u167 u166 u165 u164 u161 u160 u159 u158 u157 u156 u155 u154 u153 u152 u151 u150 u149 u148 u146 u145 u144 u143 u142 u139 u138 u136 arg0 arg2 arg4
  have u170 : P 43 := Classical.byContradiction fun opp => c61 u88 u90 u104 u105 u89 u91 u108 u109 opp arg1 u110 u111 u10 u169 u102 u103 u137 u162 u106 u107
  have u171 : ¬ P 241 := fun opp => c1637 opp u170 u11
  have u172 : ¬ P 349 := fun opp => c2516 opp u170 u12 arg0
  have u173 : ¬ P 353 := fun opp => c2839 opp u170 u33 u12 arg0
  have u174 : P 237 := Classical.byContradiction fun opp => c371 u133 u128 opp u124 u134 u127 u171 u122 u130 u126 u94 u121 u132 u125 u95 u120 u131 u129 u96 u123
  have u175 : P 345 := Classical.byContradiction fun opp => c3144 u174 opp u173 u172 u29
  have u176 : ¬ P 68 := fun opp => c1189 u175 opp arg4
  have u177 : ¬ P 72 := fun opp => c2525 u175 u174 opp arg4
  exact c92 u14 u16 u114 u119 u15 u17 u112 u9 u138 u146 u113 u118 u139 u176 u100 u101 u136 u177 u115 u116

private theorem r3176 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3009 : C3009 P)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3014 : C3014 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c494 : C494 P)
    (c1352 : C1352 P)
    (c470 : C470 P)
    (c488 : C488 P)
    (c2547 : C2547 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c417 : C417 P)
    (c1542 : C1542 P)
    (c1505 : C1505 P)
    (c432 : C432 P)
    (c2546 : C2546 P)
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
    (c1275 : C1275 P)
    (c1531 : C1531 P)
    (c1274 : C1274 P)
    (c402 : C402 P)
    (c1444 : C1444 P)
    (c3136 : C3136 P)
    (c482 : C482 P)
    (c1271 : C1271 P)
    (c479 : C479 P)
    (c485 : C485 P)
    (c471 : C471 P)
    (c467 : C467 P)
    (c465 : C465 P)
    (c473 : C473 P)
    (c1390 : C1390 P)
    (c2545 : C2545 P)
    (c476 : C476 P)
    (c463 : C463 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c1434 : C1434 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c439 : C439 P)
    (c765 : C765 P)
    (c445 : C445 P)
    (c436 : C436 P)
    (c434 : C434 P)
    (c442 : C442 P)
    (c440 : C440 P)
    (c1273 : C1273 P)
    (c457 : C457 P)
    (c433 : C433 P)
    (c2580 : C2580 P)
    (c464 : C464 P)
    (c1347 : C1347 P)
    (c2970 : C2970 P)
    (c2548 : C2548 P)
    (c1277 : C1277 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c626 : C626 P)
    (c620 : C620 P)
    (c643 : C643 P)
    (c640 : C640 P)
    (c637 : C637 P)
    (c634 : C634 P)
    (c631 : C631 P)
    (c628 : C628 P)
    (c625 : C625 P)
    (c622 : C622 P)
    (c649 : C649 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c3107 : C3107 P)
    (c2440 : C2440 P)
    (c3139 : C3139 P)
    (c2436 : C2436 P)
    (c619 : C619 P)
    (c739 : C739 P)
    (c1000 : C1000 P)
    (c3138 : C3138 P)
    : C3176 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : ¬ P 287 := fun opp => c3002 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u5 : ¬ P 307 := fun opp => c3012 opp
  have u6 : ¬ P 311 := fun opp => c3011 opp
  have u7 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u10 : ¬ P 407 := fun opp => c3014 opp
  have u11 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u12 : P 21 := Classical.byContradiction fun opp => c41 u11 opp
  have u13 : P 23 := Classical.byContradiction fun opp => c42 u12 opp
  have u14 : P 24 := Classical.byContradiction fun opp => c46 u13 opp
  have u15 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u16 : P 13 := Classical.byContradiction fun opp => c22 u15 opp
  have u17 : P 14 := Classical.byContradiction fun opp => c28 u16 opp
  have u18 : ¬ P 314 := fun opp => c494 opp u16 u17 u8 u7 u9
  have u19 : ¬ P 312 := fun opp => c1352 opp u9 u17
  have u20 : ¬ P 298 := fun opp => c470 opp u16 u17 u8 u7 u9
  have u21 : ¬ P 310 := fun opp => c488 opp u16 u17 u8 u7 u9
  have u22 : ¬ P 257 := fun opp => c2547 arg1 opp u9 u17
  have u23 : P 16 := Classical.byContradiction fun opp => c27 u16 opp
  have u24 : P 17 := Classical.byContradiction fun opp => c35 u23 opp
  have u25 : P 12 := Classical.byContradiction fun opp => c23 u15 opp
  have u26 : P 26 := Classical.byContradiction fun opp => c45 u13 opp
  have u27 : P 30 := Classical.byContradiction fun opp => c50 u26 opp
  have u28 : P 31 := Classical.byContradiction fun opp => c57 u27 opp
  have u29 : ¬ P 264 := fun opp => c417 opp arg2 u25 u17 u24 u28
  have u30 : ¬ P 259 := fun opp => c1542 opp u17 u25
  have u31 : ¬ P 271 := fun opp => c1505 opp u24 u25
  have u32 : ¬ P 274 := fun opp => c432 opp arg2 u25 u17 u24 u28
  have u33 : ¬ P 265 := fun opp => c2546 arg1 opp u27 u25
  have u34 : ¬ P 268 := fun opp => c423 opp arg2 u25 u17 u24 u28
  have u35 : ¬ P 267 := fun opp => c1519 opp u24 u17
  have u36 : ¬ P 258 := fun opp => c408 opp arg2 u25 u17 u24 u28
  have u37 : ¬ P 272 := fun opp => c1503 opp u28 u25
  have u38 : ¬ P 262 := fun opp => c414 opp arg2 u25 u17 u24 u28
  have u39 : ¬ P 266 := fun opp => c420 opp arg2 u25 u17 u24 u28
  have u40 : ¬ P 256 := fun opp => c405 opp arg2 u25 u17 u24 u28
  have u41 : ¬ P 255 := fun opp => c1565 opp u17 u25
  have u42 : ¬ P 260 := fun opp => c411 opp arg2 u25 u17 u24 u28
  have u43 : ¬ P 270 := fun opp => c426 opp arg2 u25 u17 u24 u28
  have u44 : ¬ P 261 := fun opp => c1275 arg1 opp u27
  have u45 : ¬ P 263 := fun opp => c1531 opp u24 u25
  have u46 : ¬ P 269 := fun opp => c1274 arg1 opp u27
  have u47 : P 273 := Classical.byContradiction fun opp => c402 u41 u40 u22 u36 u30 u42 u44 u38 u45 u29 u33 u39 u35 u34 u46 u43 u31 u37 opp u32
  have u48 : ¬ P 289 := fun opp => c1444 opp u47 u7
  have u49 : ¬ P 297 := fun opp => c3136 opp u47 u48 u15
  have u50 : ¬ P 306 := fun opp => c482 opp u16 u17 u8 u7 u9
  have u51 : ¬ P 305 := fun opp => c1271 arg1 opp u27
  have u52 : ¬ P 304 := fun opp => c479 opp u16 u17 u8 u7 u9
  have u53 : ¬ P 308 := fun opp => c485 opp u16 u17 u8 u7 u9
  have u54 : ¬ P 299 := fun opp => c471 opp u16 u17 u8 u7 u9
  have u55 : ¬ P 296 := fun opp => c467 opp u16 u17 u8 u7 u9
  have u56 : ¬ P 295 := fun opp => c465 opp u16 u17 u8 u7 u9
  have u57 : ¬ P 300 := fun opp => c473 opp u16 u17 u8 u7 u9
  have u58 : ¬ P 303 := fun opp => c1390 opp u7 u17
  have u59 : ¬ P 309 := fun opp => c2545 arg1 opp u27 u7
  have u60 : ¬ P 302 := fun opp => c476 opp u16 u17 u8 u7 u9
  have u61 : ¬ P 294 := fun opp => c463 opp u15 u25 u8 u3 u4
  have u62 : ¬ P 288 := fun opp => c454 opp u15 u25 u8 u3 u4
  have u63 : ¬ P 286 := fun opp => c451 opp u15 u25 u8 u3 u4
  have u64 : ¬ P 284 := fun opp => c448 opp u15 u25 u8 u3 u4
  have u65 : ¬ P 293 := fun opp => c1434 opp u47 u7
  have u66 : ¬ P 283 := fun opp => c1458 opp u3 u25
  have u67 : ¬ P 291 := fun opp => c1440 opp u3 u25
  have u68 : ¬ P 292 := fun opp => c1438 opp u4 u25
  have u69 : ¬ P 278 := fun opp => c439 opp u15 u25 u8 u3 u4
  have u70 : ¬ P 281 := fun opp => c765 arg1 opp
  have u71 : ¬ P 282 := fun opp => c445 opp u15 u25 u8 u3 u4
  have u72 : ¬ P 276 := fun opp => c436 opp u15 u25 u8 u3 u4
  have u73 : ¬ P 275 := fun opp => c434 opp u15 u25 u8 u3 u4
  have u74 : ¬ P 280 := fun opp => c442 opp u15 u25 u8 u3 u4
  have u75 : ¬ P 279 := fun opp => c440 opp u15 u25 u8 u3 u4
  have u76 : ¬ P 285 := fun opp => c1273 arg1 opp u27
  have u77 : ¬ P 290 := fun opp => c457 opp u15 u25 u8 u3 u4
  have u78 : P 277 := Classical.byContradiction fun opp => c433 u73 u72 opp u69 u75 u74 u70 u71 u66 u64 u76 u63 u2 u62 u48 u77 u67 u68 u65 u61
  have u79 : ¬ P 301 := fun opp => c2580 opp u78 u27 u15
  have u80 : P 313 := Classical.byContradiction fun opp => c464 u56 u55 u49 u20 u54 u57 u79 u60 u58 u52 u51 u50 u5 u53 u59 u21 u6 u19 opp u18
  have u81 : ¬ P 233 := fun opp => c1347 u80 opp u14
  have u82 : ¬ P 413 := fun opp => c2970 u80 opp
  have u83 : ¬ P 229 := fun opp => c2548 arg1 opp u26 u7
  have u84 : ¬ P 225 := fun opp => c1277 arg1 opp u26
  have u85 : ¬ P 2 := fun opp => c3105 opp arg2
  have u86 : ¬ P 234 := fun opp => c1671 opp u13 u85
  have u87 : ¬ P 403 := fun opp => c997 opp u1 u14
  have u88 : ¬ P 411 := fun opp => c976 opp u1 u14
  have u89 : ¬ P 412 := fun opp => c975 opp u9 u14
  have u90 : ¬ P 399 := fun opp => c626 opp u13 u14 u0 u1 u9
  have u91 : ¬ P 395 := fun opp => c620 opp u13 u14 u0 u1 u9
  have u92 : ¬ P 410 := fun opp => c643 opp u13 u14 u0 u1 u9
  have u93 : ¬ P 408 := fun opp => c640 opp u13 u14 u0 u1 u9
  have u94 : ¬ P 406 := fun opp => c637 opp u13 u14 u0 u1 u9
  have u95 : ¬ P 404 := fun opp => c634 opp u13 u14 u0 u1 u9
  have u96 : ¬ P 402 := fun opp => c631 opp u13 u14 u0 u1 u9
  have u97 : ¬ P 400 := fun opp => c628 opp u13 u14 u0 u1 u9
  have u98 : ¬ P 398 := fun opp => c625 opp u13 u14 u0 u1 u9
  have u99 : ¬ P 396 := fun opp => c622 opp u13 u14 u0 u1 u9
  have u100 : ¬ P 414 := fun opp => c649 opp u13 u14 u0 u1 u9
  have u101 : P 8 := Classical.byContradiction fun opp => c15 arg0 opp
  have u102 : P 9 := Classical.byContradiction fun opp => c17 u101 opp
  have u103 : ¬ P 3 := fun opp => c3107 opp u101 arg2
  have u104 : ¬ P 405 := fun opp => c2440 opp arg1 u27 u101
  have u105 : ¬ P 397 := fun opp => c3139 opp u81 u103 u101 u83 u86
  have u106 : ¬ P 409 := fun opp => c2436 opp u80 u9 u102
  have u107 : P 401 := Classical.byContradiction fun opp => c619 u91 u99 u105 u98 u90 u97 opp u96 u87 u95 u104 u94 u10 u93 u106 u92 u88 u89 u82 u100
  have u108 : ¬ P 217 := fun opp => c739 u107 opp
  have u109 : ¬ P 221 := fun opp => c1000 u107 opp u103
  exact c3138 arg0 u84 u108 u109 u81 u101 u83 u86

private theorem r3177 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3008 : C3008 P)
    (c3001 : C3001 P)
    (c2944 : C2944 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c3002 : C3002 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3037 : C3037 P)
    (c3133 : C3133 P)
    (c3106 : C3106 P)
    (c20 : C20 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c23 : C23 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2206 : C2206 P)
    (c42 : C42 P)
    (c1671 : C1671 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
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
    (c1531 : C1531 P)
    (c1505 : C1505 P)
    (c1244 : C1244 P)
    (c1390 : C1390 P)
    (c1519 : C1519 P)
    (c1352 : C1352 P)
    (c519 : C519 P)
    (c516 : C516 P)
    (c513 : C513 P)
    (c510 : C510 P)
    (c508 : C508 P)
    (c507 : C507 P)
    (c504 : C504 P)
    (c501 : C501 P)
    (c498 : C498 P)
    (c502 : C502 P)
    (c496 : C496 P)
    (c525 : C525 P)
    (c46 : C46 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c457 : C457 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c445 : C445 P)
    (c442 : C442 P)
    (c439 : C439 P)
    (c436 : C436 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c43 : C43 P)
    (c463 : C463 P)
    (c440 : C440 P)
    (c434 : C434 P)
    (c3061 : C3061 P)
    (c3159 : C3159 P)
    (c495 : C495 P)
    (c765 : C765 P)
    (c1271 : C1271 P)
    (c1273 : C1273 P)
    (c1274 : C1274 P)
    (c1275 : C1275 P)
    (c1277 : C1277 P)
    (c2545 : C2545 P)
    (c2546 : C2546 P)
    (c2547 : C2547 P)
    (c2548 : C2548 P)
    (c402 : C402 P)
    (c1434 : C1434 P)
    (c1444 : C1444 P)
    (c3136 : C3136 P)
    (c433 : C433 P)
    (c2580 : C2580 P)
    (c464 : C464 P)
    (c1347 : C1347 P)
    (c3064 : C3064 P)
    (c3162 : C3162 P)
    (c2331 : C2331 P)
    (c2347 : C2347 P)
    (c2333 : C2333 P)
    (c2349 : C2349 P)
    (c3176 : C3176 P)
    (c1498 : C1498 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c3169 : C3169 P)
    (c3175 : C3175 P)
    (c13 : C13 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c2249 : C2249 P)
    (c2319 : C2319 P)
    (c2808 : C2808 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c92 : C92 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c831 : C831 P)
    (c2231 : C2231 P)
    (c123 : C123 P)
    : C3177 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u4 : ¬ P 331 := fun opp => c3006 opp
  have u5 : ¬ P 327 := fun opp => c3007 opp
  have u6 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u7 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u8 : ¬ P 287 := fun opp => c3002 opp
  have u9 : ¬ P 311 := fun opp => c3011 opp
  have u10 : ¬ P 307 := fun opp => c3012 opp
  have u11 : ¬ P 62 := fun opp => c3037 opp
  have u12 : ¬ P 333 := fun opp => c3133 opp arg2
  have u13 : ¬ P 81 := fun opp => c3106 opp arg2
  have u14 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u15 : ¬ P 2 := fun opp => c3105 opp arg2
  have u16 : ¬ P 1 := fun opp => c3 opp u15
  have u17 : ¬ P 0 := fun opp => c1 opp u16
  have u18 : ¬ P 69 := fun opp => c2303 opp u14 u17
  have u19 : ¬ P 70 := fun opp => c2298 opp u14 u17
  have u20 : P 12 := Classical.byContradiction fun opp => c23 u14 opp
  have u21 : ¬ P 85 := fun opp => c2246 opp u20 u17
  have u22 : ¬ P 86 := fun opp => c2242 opp u20 u17
  have u23 : ¬ P 89 := fun opp => c2229 opp u20 u17
  have u24 : ¬ P 90 := fun opp => c2223 opp u20 u17
  have u25 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u26 : P 21 := Classical.byContradiction fun opp => c41 u25 opp
  have u27 : ¬ P 61 := fun opp => c2328 opp u26 u15
  have u28 : ¬ P 65 := fun opp => c2316 opp u26 u15
  have u29 : ¬ P 57 := fun opp => c2344 opp u14 u15
  have u30 : ¬ P 73 := fun opp => c2290 opp u14 u15
  have u31 : ¬ P 74 := fun opp => c2285 opp u14 u15
  have u32 : ¬ P 94 := fun opp => c2206 opp u14 u15
  have u33 : P 23 := Classical.byContradiction fun opp => c42 u26 opp
  have u34 : ¬ P 234 := fun opp => c1671 opp u33 u15
  have u35 : ¬ P 66 := fun opp => c2312 opp u26 u15
  have u36 : ¬ P 58 := fun opp => c2337 opp u14 u15
  have u37 : P 13 := Classical.byContradiction fun opp => c22 u14 opp
  have u38 : P 16 := Classical.byContradiction fun opp => c27 u37 opp
  have u39 : P 17 := Classical.byContradiction fun opp => c35 u38 opp
  have u40 : P 14 := Classical.byContradiction fun opp => c28 u37 opp
  have u41 : P 26 := Classical.byContradiction fun opp => c45 u33 opp
  have u42 : P 30 := Classical.byContradiction fun opp => c50 u41 opp
  have u43 : P 31 := Classical.byContradiction fun opp => c57 u42 opp
  have u44 : ¬ P 274 := fun opp => c432 opp arg2 u20 u40 u39 u43
  have u45 : ¬ P 270 := fun opp => c426 opp arg2 u20 u40 u39 u43
  have u46 : ¬ P 268 := fun opp => c423 opp arg2 u20 u40 u39 u43
  have u47 : ¬ P 266 := fun opp => c420 opp arg2 u20 u40 u39 u43
  have u48 : ¬ P 264 := fun opp => c417 opp arg2 u20 u40 u39 u43
  have u49 : ¬ P 262 := fun opp => c414 opp arg2 u20 u40 u39 u43
  have u50 : ¬ P 260 := fun opp => c411 opp arg2 u20 u40 u39 u43
  have u51 : ¬ P 258 := fun opp => c408 opp arg2 u20 u40 u39 u43
  have u52 : ¬ P 256 := fun opp => c405 opp arg2 u20 u40 u39 u43
  have u53 : ¬ P 272 := fun opp => c1503 opp u43 u20
  have u54 : ¬ P 263 := fun opp => c1531 opp u39 u20
  have u55 : ¬ P 271 := fun opp => c1505 opp u39 u20
  have u56 : ¬ P 332 := fun opp => c1244 opp u3 u39
  have u57 : ¬ P 303 := fun opp => c1390 opp u7 u40
  have u58 : ¬ P 267 := fun opp => c1519 opp u39 u40
  have u59 : ¬ P 312 := fun opp => c1352 opp u6 u40
  have u60 : ¬ P 330 := fun opp => c519 opp u38 u39 u2 u7 u3
  have u61 : ¬ P 328 := fun opp => c516 opp u38 u39 u2 u7 u3
  have u62 : ¬ P 326 := fun opp => c513 opp u38 u39 u2 u7 u3
  have u63 : ¬ P 324 := fun opp => c510 opp u38 u39 u2 u7 u3
  have u64 : ¬ P 323 := fun opp => c508 opp u38 u39 u2 u7 u3
  have u65 : ¬ P 322 := fun opp => c507 opp u38 u39 u2 u7 u3
  have u66 : ¬ P 320 := fun opp => c504 opp u38 u39 u2 u7 u3
  have u67 : ¬ P 318 := fun opp => c501 opp u38 u39 u2 u7 u3
  have u68 : ¬ P 316 := fun opp => c498 opp u38 u39 u2 u7 u3
  have u69 : ¬ P 319 := fun opp => c502 opp u38 u39 u2 u7 u3
  have u70 : ¬ P 315 := fun opp => c496 opp u38 u39 u2 u7 u3
  have u71 : ¬ P 334 := fun opp => c525 opp u38 u39 u2 u7 u3
  have u72 : P 24 := Classical.byContradiction fun opp => c46 u33 opp
  have u73 : ¬ P 255 := fun opp => c1565 opp u40 u20
  have u74 : ¬ P 259 := fun opp => c1542 opp u40 u20
  have u75 : ¬ P 290 := fun opp => c457 opp u14 u20 u0 u2 u1
  have u76 : ¬ P 288 := fun opp => c454 opp u14 u20 u0 u2 u1
  have u77 : ¬ P 286 := fun opp => c451 opp u14 u20 u0 u2 u1
  have u78 : ¬ P 284 := fun opp => c448 opp u14 u20 u0 u2 u1
  have u79 : ¬ P 282 := fun opp => c445 opp u14 u20 u0 u2 u1
  have u80 : ¬ P 280 := fun opp => c442 opp u14 u20 u0 u2 u1
  have u81 : ¬ P 278 := fun opp => c439 opp u14 u20 u0 u2 u1
  have u82 : ¬ P 276 := fun opp => c436 opp u14 u20 u0 u2 u1
  have u83 : ¬ P 283 := fun opp => c1458 opp u2 u20
  have u84 : ¬ P 291 := fun opp => c1440 opp u2 u20
  have u85 : ¬ P 292 := fun opp => c1438 opp u1 u20
  have u86 : ¬ P 314 := fun opp => c494 opp u37 u40 u0 u7 u6
  have u87 : ¬ P 306 := fun opp => c482 opp u37 u40 u0 u7 u6
  have u88 : ¬ P 310 := fun opp => c488 opp u37 u40 u0 u7 u6
  have u89 : ¬ P 302 := fun opp => c476 opp u37 u40 u0 u7 u6
  have u90 : ¬ P 300 := fun opp => c473 opp u37 u40 u0 u7 u6
  have u91 : ¬ P 296 := fun opp => c467 opp u37 u40 u0 u7 u6
  have u92 : ¬ P 308 := fun opp => c485 opp u37 u40 u0 u7 u6
  have u93 : ¬ P 304 := fun opp => c479 opp u37 u40 u0 u7 u6
  have u94 : ¬ P 298 := fun opp => c470 opp u37 u40 u0 u7 u6
  have u95 : ¬ P 299 := fun opp => c471 opp u37 u40 u0 u7 u6
  have u96 : ¬ P 295 := fun opp => c465 opp u37 u40 u0 u7 u6
  have u97 : P 22 := Classical.byContradiction fun opp => c43 u26 opp
  have u98 : ¬ P 294 := fun opp => c463 opp u14 u20 u0 u2 u1
  have u99 : ¬ P 279 := fun opp => c440 opp u14 u20 u0 u2 u1
  have u100 : ¬ P 275 := fun opp => c434 opp u14 u20 u0 u2 u1
  have u101 : ¬ P 181 := fun opp => c3061 opp arg1 arg0 u12 u38
  have u102 : ¬ P 329 := fun opp => c3159 opp u101 arg2
  have u103 : P 325 := Classical.byContradiction fun opp => c495 u70 u68 arg1 u67 u69 u66 arg0 u65 u64 u63 opp u62 u5 u61 u102 u60 u4 u56 u12 u71
  have u104 : ¬ P 281 := fun opp => c765 u103 opp
  have u105 : ¬ P 305 := fun opp => c1271 u103 opp u42
  have u106 : ¬ P 285 := fun opp => c1273 u103 opp u42
  have u107 : ¬ P 269 := fun opp => c1274 u103 opp u42
  have u108 : ¬ P 261 := fun opp => c1275 u103 opp u42
  have u109 : ¬ P 225 := fun opp => c1277 u103 opp u41
  have u110 : ¬ P 309 := fun opp => c2545 u103 opp u42 u7
  have u111 : ¬ P 265 := fun opp => c2546 u103 opp u42 u20
  have u112 : ¬ P 257 := fun opp => c2547 u103 opp u6 u40
  have u113 : ¬ P 229 := fun opp => c2548 u103 opp u41 u7
  have u114 : P 273 := Classical.byContradiction fun opp => c402 u73 u52 u112 u51 u74 u50 u108 u49 u54 u48 u111 u47 u58 u46 u107 u45 u55 u53 opp u44
  have u115 : ¬ P 293 := fun opp => c1434 opp u114 u7
  have u116 : ¬ P 289 := fun opp => c1444 opp u114 u7
  have u117 : ¬ P 297 := fun opp => c3136 opp u114 u116 u14
  have u118 : P 277 := Classical.byContradiction fun opp => c433 u100 u82 opp u81 u99 u80 u104 u79 u83 u78 u106 u77 u8 u76 u116 u75 u84 u85 u115 u98
  have u119 : ¬ P 301 := fun opp => c2580 opp u118 u42 u14
  have u120 : P 313 := Classical.byContradiction fun opp => c464 u96 u91 u117 u94 u95 u90 u119 u89 u57 u93 u105 u87 u10 u92 u110 u88 u9 u59 opp u86
  have u121 : ¬ P 233 := fun opp => c1347 u120 opp u72
  have u122 : ¬ P 4 := fun opp => c3064 u120 opp
  have u123 : ¬ P 5 := fun opp => c3162 opp u122 u101 arg2
  have u124 : ¬ P 60 := fun opp => c2331 opp u15 u123
  have u125 : ¬ P 56 := fun opp => c2347 opp u15 u123
  have u126 : ¬ P 59 := fun opp => c2333 opp u17 u123
  have u127 : ¬ P 55 := fun opp => c2349 opp u17 u123
  have u128 : ¬ P 7 := fun opp => c3176 opp u103 arg2
  have u129 : ¬ P 71 := fun opp => c1498 u114 opp u128
  have u130 : ¬ P 63 := fun opp => c2607 u114 opp u16 u128
  have u131 : ¬ P 67 := fun opp => c2606 u114 opp u122 u128
  have u132 : ¬ P 8 := fun opp => c3169 opp u128 u121 u113 u109 u34
  have u133 : P 44 := Classical.byContradiction fun opp => c3175 u128 opp u123 u103 arg2
  have u134 : ¬ P 6 := fun opp => c13 opp u132
  have u135 : ¬ P 91 := fun opp => c1497 u114 opp u132
  have u136 : ¬ P 83 := fun opp => c2605 u114 opp u16 u132
  have u137 : ¬ P 87 := fun opp => c2604 u114 opp u122 u132
  have u138 : ¬ P 84 := fun opp => c2249 opp u133 u72
  have u139 : ¬ P 64 := fun opp => c2319 opp u133 u33
  have u140 : ¬ P 68 := fun opp => c2808 opp u133 u41 u25
  have u141 : ¬ P 3 := fun opp => c6 opp u134
  have u142 : ¬ P 80 := fun opp => c2263 opp u141 u134
  have u143 : ¬ P 76 := fun opp => c2279 opp u141 u134
  have u144 : ¬ P 79 := fun opp => c2265 opp u17 u134
  have u145 : ¬ P 75 := fun opp => c2281 opp u17 u134
  have u146 : ¬ P 93 := fun opp => c2211 opp u97 u134
  have u147 : P 72 := Classical.byContradiction fun opp => c92 u127 u125 u29 u36 u126 u124 u27 u11 u130 u139 u28 u35 u131 u140 u18 u19 u129 opp u30 u31
  have u148 : ¬ P 82 := fun opp => c2256 opp u97 u141
  have u149 : ¬ P 78 := fun opp => c2269 opp u20 u141
  have u150 : ¬ P 77 := fun opp => c2276 opp u20 u141
  have u151 : ¬ P 92 := fun opp => c831 opp u147
  have u152 : ¬ P 88 := fun opp => c2231 opp u147 u20
  exact c123 u145 u143 u150 u149 u144 u142 u13 u148 u136 u138 u21 u22 u137 u152 u23 u24 u135 u151 u146 u32

private theorem r3178 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2276 : C2276 P)
    (c2269 : C2269 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c2256 : C2256 P)
    (c2211 : C2211 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c10 : C10 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c8 : C8 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c2808 : C2808 P)
    (c2319 : C2319 P)
    (c46 : C46 P)
    (c2249 : C2249 P)
    (c3106 : C3106 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2206 : C2206 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c1498 : C1498 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c92 : C92 P)
    (c831 : C831 P)
    (c2231 : C2231 P)
    (c123 : C123 P)
    : C3178 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u2 : P 12 := Classical.byContradiction fun opp => c23 u1 opp
  have u3 : ¬ P 6 := fun opp => c13 opp arg1
  have u4 : ¬ P 3 := fun opp => c6 opp u3
  have u5 : ¬ P 77 := fun opp => c2276 opp u2 u4
  have u6 : ¬ P 78 := fun opp => c2269 opp u2 u4
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 22 := Classical.byContradiction fun opp => c43 u8 opp
  have u10 : ¬ P 82 := fun opp => c2256 opp u9 u4
  have u11 : ¬ P 93 := fun opp => c2211 opp u9 u3
  have u12 : ¬ P 2 := fun opp => c3105 opp arg4
  have u13 : ¬ P 1 := fun opp => c3 opp u12
  have u14 : ¬ P 0 := fun opp => c1 opp u13
  have u15 : ¬ P 75 := fun opp => c2281 opp u14 u3
  have u16 : ¬ P 79 := fun opp => c2265 opp u14 u3
  have u17 : ¬ P 76 := fun opp => c2279 opp u4 u3
  have u18 : ¬ P 80 := fun opp => c2263 opp u4 u3
  have u19 : ¬ P 5 := fun opp => c10 opp arg2
  have u20 : ¬ P 55 := fun opp => c2349 opp u14 u19
  have u21 : ¬ P 59 := fun opp => c2333 opp u14 u19
  have u22 : ¬ P 56 := fun opp => c2347 opp u12 u19
  have u23 : ¬ P 60 := fun opp => c2331 opp u12 u19
  have u24 : ¬ P 4 := fun opp => c8 opp u19
  have u25 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u26 : P 26 := Classical.byContradiction fun opp => c45 u25 opp
  have u27 : ¬ P 68 := fun opp => c2808 opp arg3 u26 u7
  have u28 : ¬ P 64 := fun opp => c2319 opp arg3 u25
  have u29 : P 24 := Classical.byContradiction fun opp => c46 u25 opp
  have u30 : ¬ P 84 := fun opp => c2249 opp arg3 u29
  have u31 : ¬ P 81 := fun opp => c3106 opp arg4
  have u32 : ¬ P 69 := fun opp => c2303 opp u1 u14
  have u33 : ¬ P 70 := fun opp => c2298 opp u1 u14
  have u34 : ¬ P 85 := fun opp => c2246 opp u2 u14
  have u35 : ¬ P 86 := fun opp => c2242 opp u2 u14
  have u36 : ¬ P 89 := fun opp => c2229 opp u2 u14
  have u37 : ¬ P 90 := fun opp => c2223 opp u2 u14
  have u38 : ¬ P 61 := fun opp => c2328 opp u8 u12
  have u39 : ¬ P 65 := fun opp => c2316 opp u8 u12
  have u40 : ¬ P 57 := fun opp => c2344 opp u1 u12
  have u41 : ¬ P 73 := fun opp => c2290 opp u1 u12
  have u42 : ¬ P 74 := fun opp => c2285 opp u1 u12
  have u43 : ¬ P 94 := fun opp => c2206 opp u1 u12
  have u44 : ¬ P 66 := fun opp => c2312 opp u8 u12
  have u45 : ¬ P 58 := fun opp => c2337 opp u1 u12
  have u46 : ¬ P 71 := fun opp => c1498 arg0 opp arg2
  have u47 : ¬ P 63 := fun opp => c2607 arg0 opp u13 arg2
  have u48 : ¬ P 67 := fun opp => c2606 arg0 opp u24 arg2
  have u49 : ¬ P 91 := fun opp => c1497 arg0 opp arg1
  have u50 : ¬ P 83 := fun opp => c2605 arg0 opp u13 arg1
  have u51 : ¬ P 87 := fun opp => c2604 arg0 opp u24 arg1
  have u52 : P 72 := Classical.byContradiction fun opp => c92 u20 u22 u40 u45 u21 u23 u38 u0 u47 u28 u39 u44 u48 u27 u32 u33 u46 opp u41 u42
  have u53 : ¬ P 92 := fun opp => c831 opp u52
  have u54 : ¬ P 88 := fun opp => c2231 opp u52 u2
  exact c123 u15 u17 u5 u6 u16 u18 u31 u10 u50 u30 u34 u35 u51 u54 u36 u37 u49 u53 u11 u43

private theorem r3179 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2120 : C2120 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c2131 : C2131 P)
    (c2138 : C2138 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1904 : C1904 P)
    (c1896 : C1896 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1882 : C1882 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c1866 : C1866 P)
    (c1862 : C1862 P)
    (c1847 : C1847 P)
    (c1842 : C1842 P)
    (c23 : C23 P)
    (c2073 : C2073 P)
    (c1851 : C1851 P)
    (c803 : C803 P)
    (c3128 : C3128 P)
    (c1817 : C1817 P)
    (c2105 : C2105 P)
    (c2085 : C2085 P)
    (c1 : C1 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c806 : C806 P)
    (c1835 : C1835 P)
    (c1877 : C1877 P)
    (c2097 : C2097 P)
    (c2115 : C2115 P)
    (c2760 : C2760 P)
    (c278 : C278 P)
    (c2954 : C2954 P)
    (c807 : C807 P)
    : C3179 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg6 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : P 24 := Classical.byContradiction fun opp => c46 u2 opp
  have u4 : ¬ P 6 := fun opp => c13 opp arg2
  have u5 : ¬ P 3 := fun opp => c6 opp u4
  have u6 : ¬ P 122 := fun opp => c2120 opp u3 u5
  have u7 : P 11 := Classical.byContradiction fun opp => c20 arg6 opp
  have u8 : P 13 := Classical.byContradiction fun opp => c22 u7 opp
  have u9 : P 14 := Classical.byContradiction fun opp => c28 u8 opp
  have u10 : ¬ P 118 := fun opp => c2131 opp u9 u5
  have u11 : ¬ P 117 := fun opp => c2138 opp u9 u5
  have u12 : P 16 := Classical.byContradiction fun opp => c27 u8 opp
  have u13 : P 17 := Classical.byContradiction fun opp => c35 u12 opp
  have u14 : ¬ P 177 := fun opp => c1904 opp u13 u4
  have u15 : ¬ P 178 := fun opp => c1896 opp u13 u4
  have u16 : P 26 := Classical.byContradiction fun opp => c45 u2 opp
  have u17 : P 27 := Classical.byContradiction fun opp => c51 u16 opp
  have u18 : ¬ P 182 := fun opp => c1882 opp u17 u4
  have u19 : ¬ P 175 := fun opp => c1910 opp arg3 arg2
  have u20 : ¬ P 179 := fun opp => c1892 opp arg3 arg2
  have u21 : ¬ P 2 := fun opp => c3105 opp arg6
  have u22 : ¬ P 1 := fun opp => c3 opp u21
  have u23 : ¬ P 115 := fun opp => c2143 opp u22 arg2
  have u24 : ¬ P 119 := fun opp => c2127 opp u22 arg2
  have u25 : ¬ P 176 := fun opp => c1908 opp u4 arg2
  have u26 : ¬ P 180 := fun opp => c1890 opp u4 arg2
  have u27 : ¬ P 185 := fun opp => c1866 opp u13 arg3
  have u28 : ¬ P 186 := fun opp => c1862 opp u13 arg3
  have u29 : ¬ P 189 := fun opp => c1847 opp u13 arg3
  have u30 : ¬ P 190 := fun opp => c1842 opp u13 arg3
  have u31 : P 12 := Classical.byContradiction fun opp => c23 u7 opp
  have u32 : ¬ P 132 := fun opp => c2073 opp arg4 u31
  have u33 : ¬ P 188 := fun opp => c1851 opp arg4 u13
  have u34 : ¬ P 192 := fun opp => c803 opp arg4
  have u35 : ¬ P 193 := fun opp => c3128 opp arg6
  have u36 : ¬ P 194 := fun opp => c1817 opp u0 u22
  have u37 : ¬ P 126 := fun opp => c2105 opp u9 u22
  have u38 : ¬ P 130 := fun opp => c2085 opp u9 u22
  have u39 : ¬ P 0 := fun opp => c1 opp u22
  have u40 : P 30 := Classical.byContradiction fun opp => c50 u16 opp
  have u41 : P 31 := Classical.byContradiction fun opp => c57 u40 opp
  have u42 : ¬ P 187 := fun opp => c806 opp arg0
  have u43 : ¬ P 191 := fun opp => c1835 opp arg0 arg2
  have u44 : ¬ P 183 := fun opp => c1877 opp arg0 u41
  have u45 : ¬ P 127 := fun opp => c2097 opp arg0 u39
  have u46 : ¬ P 123 := fun opp => c2115 opp arg0 u41
  have u47 : ¬ P 131 := fun opp => c2760 opp arg0 u41 u5
  have u48 : P 184 := Classical.byContradiction fun opp => c278 u19 u25 u14 u15 u20 u26 arg5 u18 u44 opp u27 u28 u42 u33 u29 u30 u43 u34 u35 u36
  have u49 : P 124 := Classical.byContradiction fun opp => c2954 u3 u23 u24 u6 opp u47 u46 u45 u37 arg1 u32 arg2 u11 u5 u10 u38
  exact c807 u48 u49

private theorem r3180 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c19 : C19 P)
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
    (c1511 : C1511 P)
    (c1512 : C1512 P)
    (c2609 : C2609 P)
    (c2610 : C2610 P)
    (c371 : C371 P)
    : C3180 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u2 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u3 : P 16 := Classical.byContradiction fun opp => c27 u2 opp
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 30 := Classical.byContradiction fun opp => c50 u7 opp
  have u9 : ¬ P 250 := fun opp => c395 opp arg2 u1 u2 u3 u8
  have u10 : ¬ P 246 := fun opp => c389 opp arg2 u1 u2 u3 u8
  have u11 : ¬ P 242 := fun opp => c383 opp arg2 u1 u2 u3 u8
  have u12 : ¬ P 254 := fun opp => c401 opp arg2 u1 u2 u3 u8
  have u13 : ¬ P 238 := fun opp => c377 opp arg2 u1 u2 u3 u8
  have u14 : ¬ P 248 := fun opp => c392 opp arg2 u1 u2 u3 u8
  have u15 : ¬ P 244 := fun opp => c386 opp arg2 u1 u2 u3 u8
  have u16 : ¬ P 240 := fun opp => c380 opp arg2 u1 u2 u3 u8
  have u17 : ¬ P 236 := fun opp => c374 opp arg2 u1 u2 u3 u8
  have u18 : ¬ P 252 := fun opp => c1581 opp u8 u1
  have u19 : ¬ P 243 := fun opp => c1619 opp u3 u1
  have u20 : ¬ P 251 := fun opp => c1583 opp u3 u1
  have u21 : ¬ P 247 := fun opp => c1599 opp u3 u2
  have u22 : ¬ P 235 := fun opp => c1668 opp u2 u1
  have u23 : ¬ P 239 := fun opp => c1642 opp u2 u1
  have u24 : ¬ P 253 := fun opp => c1511 arg0 opp u0
  have u25 : ¬ P 249 := fun opp => c1512 arg0 opp u0
  have u26 : ¬ P 245 := fun opp => c2609 arg0 opp u0 u3
  have u27 : ¬ P 241 := fun opp => c2610 arg0 opp u0 u2
  exact c371 u22 u17 arg1 u13 u23 u16 u27 u11 u19 u15 u26 u10 u21 u14 u25 u9 u20 u18 u24 u12

private theorem r3181 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2943 : C2943 P)
    (c2999 : C2999 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c28 : C28 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c1343 : C1343 P)
    (c1398 : C1398 P)
    (c464 : C464 P)
    : C3181 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : ¬ P 311 := fun opp => c3011 opp
  have u4 : ¬ P 307 := fun opp => c3012 opp
  have u5 : P 14 := Classical.byContradiction fun opp => c28 arg4 opp
  have u6 : ¬ P 303 := fun opp => c1390 opp u0 u5
  have u7 : ¬ P 312 := fun opp => c1352 opp u1 u5
  have u8 : ¬ P 314 := fun opp => c494 opp arg4 u5 u2 u0 u1
  have u9 : ¬ P 306 := fun opp => c482 opp arg4 u5 u2 u0 u1
  have u10 : ¬ P 310 := fun opp => c488 opp arg4 u5 u2 u0 u1
  have u11 : ¬ P 302 := fun opp => c476 opp arg4 u5 u2 u0 u1
  have u12 : ¬ P 300 := fun opp => c473 opp arg4 u5 u2 u0 u1
  have u13 : ¬ P 296 := fun opp => c467 opp arg4 u5 u2 u0 u1
  have u14 : ¬ P 308 := fun opp => c485 opp arg4 u5 u2 u0 u1
  have u15 : ¬ P 304 := fun opp => c479 opp arg4 u5 u2 u0 u1
  have u16 : ¬ P 298 := fun opp => c470 opp arg4 u5 u2 u0 u1
  have u17 : ¬ P 299 := fun opp => c471 opp arg4 u5 u2 u0 u1
  have u18 : ¬ P 295 := fun opp => c465 opp arg4 u5 u2 u0 u1
  have u19 : ¬ P 313 := fun opp => c1343 opp arg0 u1
  have u20 : ¬ P 301 := fun opp => c1398 opp arg0 u2
  exact c464 u18 u13 arg1 u16 u17 u12 u20 u11 u6 u15 arg2 u9 u4 u14 arg3 u10 u3 u7 u19 u8

private theorem r3182 (P : Nat → Prop)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1904 : C1904 P)
    (c1896 : C1896 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1882 : C1882 P)
    (c1866 : C1866 P)
    (c1862 : C1862 P)
    (c1847 : C1847 P)
    (c1842 : C1842 P)
    (c1851 : C1851 P)
    (c803 : C803 P)
    (c3128 : C3128 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1817 : C1817 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c1857 : C1857 P)
    (c1876 : C1876 P)
    (c2708 : C2708 P)
    (c278 : C278 P)
    : C3182 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg10 opp
  have u1 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u2 : P 16 := Classical.byContradiction fun opp => c27 u1 opp
  have u3 : P 17 := Classical.byContradiction fun opp => c35 u2 opp
  have u4 : ¬ P 177 := fun opp => c1904 opp u3 arg6
  have u5 : ¬ P 178 := fun opp => c1896 opp u3 arg6
  have u6 : P 20 := Classical.byContradiction fun opp => c19 arg10 opp
  have u7 : P 21 := Classical.byContradiction fun opp => c41 u6 opp
  have u8 : P 23 := Classical.byContradiction fun opp => c42 u7 opp
  have u9 : P 26 := Classical.byContradiction fun opp => c45 u8 opp
  have u10 : P 27 := Classical.byContradiction fun opp => c51 u9 opp
  have u11 : ¬ P 182 := fun opp => c1882 opp u10 arg6
  have u12 : ¬ P 185 := fun opp => c1866 opp u3 arg7
  have u13 : ¬ P 186 := fun opp => c1862 opp u3 arg7
  have u14 : ¬ P 189 := fun opp => c1847 opp u3 arg7
  have u15 : ¬ P 190 := fun opp => c1842 opp u3 arg7
  have u16 : ¬ P 188 := fun opp => c1851 opp arg8 u3
  have u17 : ¬ P 192 := fun opp => c803 opp arg8
  have u18 : ¬ P 193 := fun opp => c3128 opp arg10
  have u19 : ¬ P 2 := fun opp => c3105 opp arg10
  have u20 : ¬ P 1 := fun opp => c3 opp u19
  have u21 : ¬ P 194 := fun opp => c1817 opp u6 u20
  have u22 : P 30 := Classical.byContradiction fun opp => c50 u9 opp
  have u23 : P 31 := Classical.byContradiction fun opp => c57 u22 opp
  have u24 : ¬ P 187 := fun opp => c1857 opp arg0 u23
  have u25 : ¬ P 183 := fun opp => c1876 opp arg0 u23
  have u26 : ¬ P 191 := fun opp => c2708 opp arg0 u23 arg6
  exact c278 arg2 arg4 u4 u5 arg3 arg5 arg9 u11 u25 arg1 u12 u13 u24 u16 u14 u15 u26 u17 u18 u21

private theorem r3183 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3005 : C3005 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3037 : C3037 P)
    (c2999 : C2999 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c10 : C10 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c8 : C8 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c2808 : C2808 P)
    (c2319 : C2319 P)
    (c46 : C46 P)
    (c2249 : C2249 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c1293 : C1293 P)
    (c28 : C28 P)
    (c1294 : C1294 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3181 : C3181 P)
    (c2552 : C2552 P)
    (c1303 : C1303 P)
    (c1298 : C1298 P)
    (c3106 : C3106 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2206 : C2206 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c27 : C27 P)
    (c35 : C35 P)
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
    (c1390 : C1390 P)
    (c1519 : C1519 P)
    (c1352 : C1352 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c43 : C43 P)
    (c13 : C13 P)
    (c1890 : C1890 P)
    (c1908 : C1908 P)
    (c1892 : C1892 P)
    (c1910 : C1910 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c3178 : C3178 P)
    (c402 : C402 P)
    (c2508 : C2508 P)
    (c2581 : C2581 P)
    (c2845 : C2845 P)
    (c3180 : C3180 P)
    (c464 : C464 P)
    (c3144 : C3144 P)
    (c1150 : C1150 P)
    (c2499 : C2499 P)
    (c2500 : C2500 P)
    (c92 : C92 P)
    (c831 : C831 P)
    (c2091 : C2091 P)
    (c2231 : C2231 P)
    (c2685 : C2685 P)
    (c3179 : C3179 P)
    (c3182 : C3182 P)
    (c123 : C123 P)
    (c1513 : C1513 P)
    (c2572 : C2572 P)
    : C3183 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : ¬ P 307 := fun opp => c3012 opp
  have u6 : ¬ P 62 := fun opp => c3037 opp
  have u7 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u8 : ¬ P 2 := fun opp => c3105 opp arg4
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 5 := fun opp => c10 opp arg1
  have u12 : ¬ P 55 := fun opp => c2349 opp u10 u11
  have u13 : ¬ P 59 := fun opp => c2333 opp u10 u11
  have u14 : ¬ P 56 := fun opp => c2347 opp u8 u11
  have u15 : ¬ P 60 := fun opp => c2331 opp u8 u11
  have u16 : ¬ P 4 := fun opp => c8 opp u11
  have u17 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u18 : P 21 := Classical.byContradiction fun opp => c41 u17 opp
  have u19 : P 23 := Classical.byContradiction fun opp => c42 u18 opp
  have u20 : P 26 := Classical.byContradiction fun opp => c45 u19 opp
  have u21 : ¬ P 68 := fun opp => c2808 opp arg2 u20 u17
  have u22 : ¬ P 64 := fun opp => c2319 opp arg2 u19
  have u23 : P 24 := Classical.byContradiction fun opp => c46 u19 opp
  have u24 : ¬ P 84 := fun opp => c2249 opp arg2 u23
  have u25 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u26 : P 13 := Classical.byContradiction fun opp => c22 u25 opp
  have u27 : ¬ P 309 := fun opp => c1293 arg3 opp u7
  have u28 : P 14 := Classical.byContradiction fun opp => c28 u26 opp
  have u29 : ¬ P 305 := fun opp => c1294 arg3 opp u28
  have u30 : P 12 := Classical.byContradiction fun opp => c23 u25 opp
  have u31 : ¬ P 297 := fun opp => c1295 arg3 opp u30
  have u32 : ¬ P 265 := fun opp => c3181 opp u31 u29 u27 u26
  have u33 : ¬ P 257 := fun opp => c2552 arg3 opp u2 u30
  have u34 : ¬ P 181 := fun opp => c1303 arg3 opp u1
  have u35 : ¬ P 261 := fun opp => c1298 arg3 opp u1
  have u36 : ¬ P 81 := fun opp => c3106 opp arg4
  have u37 : ¬ P 69 := fun opp => c2303 opp u25 u10
  have u38 : ¬ P 70 := fun opp => c2298 opp u25 u10
  have u39 : ¬ P 85 := fun opp => c2246 opp u30 u10
  have u40 : ¬ P 86 := fun opp => c2242 opp u30 u10
  have u41 : ¬ P 89 := fun opp => c2229 opp u30 u10
  have u42 : ¬ P 90 := fun opp => c2223 opp u30 u10
  have u43 : ¬ P 61 := fun opp => c2328 opp u18 u8
  have u44 : ¬ P 65 := fun opp => c2316 opp u18 u8
  have u45 : ¬ P 57 := fun opp => c2344 opp u25 u8
  have u46 : ¬ P 73 := fun opp => c2290 opp u25 u8
  have u47 : ¬ P 74 := fun opp => c2285 opp u25 u8
  have u48 : ¬ P 94 := fun opp => c2206 opp u25 u8
  have u49 : ¬ P 66 := fun opp => c2312 opp u18 u8
  have u50 : ¬ P 58 := fun opp => c2337 opp u25 u8
  have u51 : P 16 := Classical.byContradiction fun opp => c27 u26 opp
  have u52 : P 17 := Classical.byContradiction fun opp => c35 u51 opp
  have u53 : P 30 := Classical.byContradiction fun opp => c50 u20 opp
  have u54 : P 31 := Classical.byContradiction fun opp => c57 u53 opp
  have u55 : ¬ P 274 := fun opp => c432 opp arg4 u30 u28 u52 u54
  have u56 : ¬ P 270 := fun opp => c426 opp arg4 u30 u28 u52 u54
  have u57 : ¬ P 268 := fun opp => c423 opp arg4 u30 u28 u52 u54
  have u58 : ¬ P 266 := fun opp => c420 opp arg4 u30 u28 u52 u54
  have u59 : ¬ P 264 := fun opp => c417 opp arg4 u30 u28 u52 u54
  have u60 : ¬ P 262 := fun opp => c414 opp arg4 u30 u28 u52 u54
  have u61 : ¬ P 260 := fun opp => c411 opp arg4 u30 u28 u52 u54
  have u62 : ¬ P 258 := fun opp => c408 opp arg4 u30 u28 u52 u54
  have u63 : ¬ P 256 := fun opp => c405 opp arg4 u30 u28 u52 u54
  have u64 : ¬ P 272 := fun opp => c1503 opp u54 u30
  have u65 : ¬ P 263 := fun opp => c1531 opp u52 u30
  have u66 : ¬ P 271 := fun opp => c1505 opp u52 u30
  have u67 : ¬ P 303 := fun opp => c1390 opp u3 u28
  have u68 : ¬ P 267 := fun opp => c1519 opp u52 u28
  have u69 : ¬ P 312 := fun opp => c1352 opp u0 u28
  have u70 : ¬ P 255 := fun opp => c1565 opp u28 u30
  have u71 : ¬ P 259 := fun opp => c1542 opp u28 u30
  have u72 : ¬ P 314 := fun opp => c494 opp u26 u28 u7 u3 u0
  have u73 : ¬ P 306 := fun opp => c482 opp u26 u28 u7 u3 u0
  have u74 : ¬ P 310 := fun opp => c488 opp u26 u28 u7 u3 u0
  have u75 : ¬ P 302 := fun opp => c476 opp u26 u28 u7 u3 u0
  have u76 : ¬ P 300 := fun opp => c473 opp u26 u28 u7 u3 u0
  have u77 : ¬ P 296 := fun opp => c467 opp u26 u28 u7 u3 u0
  have u78 : ¬ P 308 := fun opp => c485 opp u26 u28 u7 u3 u0
  have u79 : ¬ P 304 := fun opp => c479 opp u26 u28 u7 u3 u0
  have u80 : ¬ P 298 := fun opp => c470 opp u26 u28 u7 u3 u0
  have u81 : ¬ P 299 := fun opp => c471 opp u26 u28 u7 u3 u0
  have u82 : ¬ P 295 := fun opp => c465 opp u26 u28 u7 u3 u0
  have u83 : P 22 := Classical.byContradiction fun opp => c43 u18 opp
  have u84 : ¬ P 6 := fun opp => c13 opp arg0
  have u85 : ¬ P 180 := fun opp => c1890 opp u84 arg0
  have u86 : ¬ P 176 := fun opp => c1908 opp u84 arg0
  have u87 : ¬ P 179 := fun opp => c1892 opp u16 arg0
  have u88 : ¬ P 175 := fun opp => c1910 opp u16 arg0
  have u89 : ¬ P 3 := fun opp => c6 opp u84
  have u90 : ¬ P 80 := fun opp => c2263 opp u89 u84
  have u91 : ¬ P 76 := fun opp => c2279 opp u89 u84
  have u92 : ¬ P 79 := fun opp => c2265 opp u10 u84
  have u93 : ¬ P 75 := fun opp => c2281 opp u10 u84
  have u94 : ¬ P 93 := fun opp => c2211 opp u83 u84
  have u95 : ¬ P 82 := fun opp => c2256 opp u83 u89
  have u96 : ¬ P 78 := fun opp => c2269 opp u30 u89
  have u97 : ¬ P 77 := fun opp => c2276 opp u30 u89
  have u98 : ¬ P 273 := fun opp => c3178 opp arg0 arg1 arg2 arg4
  have u99 : P 269 := Classical.byContradiction fun opp => c402 u70 u63 u33 u62 u71 u61 u35 u60 u65 u59 u32 u58 u68 u57 opp u56 u66 u64 u98 u55
  have u100 : ¬ P 349 := fun opp => c2508 opp u99 u3 arg1
  have u101 : ¬ P 301 := fun opp => c2581 opp u99 u53 u28
  have u102 : ¬ P 345 := fun opp => c2845 opp u99 u3 u51 u11
  have u103 : P 237 := Classical.byContradiction fun opp => c3180 u99 opp arg4
  have u104 : P 313 := Classical.byContradiction fun opp => c464 u82 u77 u31 u80 u81 u76 u101 u75 u67 u79 u29 u73 u5 u78 u27 u74 u4 u69 opp u72
  have u105 : P 353 := Classical.byContradiction fun opp => c3144 u103 u102 opp u100 u17
  have u106 : ¬ P 71 := fun opp => c1150 u105 opp arg1
  have u107 : ¬ P 67 := fun opp => c2499 u105 opp u16 arg1
  have u108 : ¬ P 63 := fun opp => c2500 u105 opp u9 arg1
  have u109 : P 72 := Classical.byContradiction fun opp => c92 u12 u14 u45 u50 u13 u15 u43 u6 u108 u22 u44 u49 u107 u21 u37 u38 u106 opp u46 u47
  have u110 : ¬ P 92 := fun opp => c831 opp u109
  have u111 : ¬ P 128 := fun opp => c2091 opp u109 u30
  have u112 : ¬ P 88 := fun opp => c2231 opp u109 u30
  have u113 : ¬ P 184 := fun opp => c2685 u103 opp u109 u7
  have u114 : ¬ P 83 := fun opp => c3179 opp u111 arg0 u16 arg2 u34 arg4
  have u115 : ¬ P 87 := fun opp => c3182 opp u113 u88 u87 u86 u85 u84 u16 arg2 u34 arg4
  have u116 : P 91 := Classical.byContradiction fun opp => c123 u93 u91 u97 u96 u92 u90 u36 u95 u114 u24 u39 u40 u115 u112 u41 u42 opp u110 u94 u48
  have u117 : ¬ P 9 := fun opp => c1513 u99 u116 opp
  exact c2572 u104 u116 u54 u117

private theorem r3184 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3002 : C3002 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c1293 : C1293 P)
    (c28 : C28 P)
    (c1294 : C1294 P)
    (c23 : C23 P)
    (c1295 : C1295 P)
    (c3181 : C3181 P)
    (c2552 : C2552 P)
    (c1298 : C1298 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1297 : C1297 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c1296 : C1296 P)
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
    (c457 : C457 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c445 : C445 P)
    (c442 : C442 P)
    (c439 : C439 P)
    (c436 : C436 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c463 : C463 P)
    (c440 : C440 P)
    (c434 : C434 P)
    (c2580 : C2580 P)
    (c2581 : C2581 P)
    (c402 : C402 P)
    (c1434 : C1434 P)
    (c1444 : C1444 P)
    (c433 : C433 P)
    : C3184 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 287 := fun opp => c3002 opp
  have u5 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u6 : P 13 := Classical.byContradiction fun opp => c22 u5 opp
  have u7 : ¬ P 309 := fun opp => c1293 arg1 opp u2
  have u8 : P 14 := Classical.byContradiction fun opp => c28 u6 opp
  have u9 : ¬ P 305 := fun opp => c1294 arg1 opp u8
  have u10 : P 12 := Classical.byContradiction fun opp => c23 u5 opp
  have u11 : ¬ P 297 := fun opp => c1295 arg1 opp u10
  have u12 : ¬ P 265 := fun opp => c3181 opp u11 u9 u7 u6
  have u13 : ¬ P 257 := fun opp => c2552 arg1 opp u1 u10
  have u14 : ¬ P 261 := fun opp => c1298 arg1 opp u0
  have u15 : P 16 := Classical.byContradiction fun opp => c27 u6 opp
  have u16 : P 17 := Classical.byContradiction fun opp => c35 u15 opp
  have u17 : ¬ P 281 := fun opp => c1297 arg1 opp u16
  have u18 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u19 : P 21 := Classical.byContradiction fun opp => c41 u18 opp
  have u20 : P 23 := Classical.byContradiction fun opp => c42 u19 opp
  have u21 : P 26 := Classical.byContradiction fun opp => c45 u20 opp
  have u22 : P 30 := Classical.byContradiction fun opp => c50 u21 opp
  have u23 : ¬ P 285 := fun opp => c1296 arg1 opp u22
  have u24 : P 31 := Classical.byContradiction fun opp => c57 u22 opp
  have u25 : ¬ P 274 := fun opp => c432 opp arg2 u10 u8 u16 u24
  have u26 : ¬ P 270 := fun opp => c426 opp arg2 u10 u8 u16 u24
  have u27 : ¬ P 268 := fun opp => c423 opp arg2 u10 u8 u16 u24
  have u28 : ¬ P 266 := fun opp => c420 opp arg2 u10 u8 u16 u24
  have u29 : ¬ P 264 := fun opp => c417 opp arg2 u10 u8 u16 u24
  have u30 : ¬ P 262 := fun opp => c414 opp arg2 u10 u8 u16 u24
  have u31 : ¬ P 260 := fun opp => c411 opp arg2 u10 u8 u16 u24
  have u32 : ¬ P 258 := fun opp => c408 opp arg2 u10 u8 u16 u24
  have u33 : ¬ P 256 := fun opp => c405 opp arg2 u10 u8 u16 u24
  have u34 : ¬ P 272 := fun opp => c1503 opp u24 u10
  have u35 : ¬ P 263 := fun opp => c1531 opp u16 u10
  have u36 : ¬ P 271 := fun opp => c1505 opp u16 u10
  have u37 : ¬ P 267 := fun opp => c1519 opp u16 u8
  have u38 : ¬ P 255 := fun opp => c1565 opp u8 u10
  have u39 : ¬ P 259 := fun opp => c1542 opp u8 u10
  have u40 : ¬ P 290 := fun opp => c457 opp u5 u10 u2 u0 u1
  have u41 : ¬ P 288 := fun opp => c454 opp u5 u10 u2 u0 u1
  have u42 : ¬ P 286 := fun opp => c451 opp u5 u10 u2 u0 u1
  have u43 : ¬ P 284 := fun opp => c448 opp u5 u10 u2 u0 u1
  have u44 : ¬ P 282 := fun opp => c445 opp u5 u10 u2 u0 u1
  have u45 : ¬ P 280 := fun opp => c442 opp u5 u10 u2 u0 u1
  have u46 : ¬ P 278 := fun opp => c439 opp u5 u10 u2 u0 u1
  have u47 : ¬ P 276 := fun opp => c436 opp u5 u10 u2 u0 u1
  have u48 : ¬ P 283 := fun opp => c1458 opp u0 u10
  have u49 : ¬ P 291 := fun opp => c1440 opp u0 u10
  have u50 : ¬ P 292 := fun opp => c1438 opp u1 u10
  have u51 : ¬ P 294 := fun opp => c463 opp u5 u10 u2 u0 u1
  have u52 : ¬ P 279 := fun opp => c440 opp u5 u10 u2 u0 u1
  have u53 : ¬ P 275 := fun opp => c434 opp u5 u10 u2 u0 u1
  have u54 : ¬ P 277 := fun opp => c2580 arg0 opp u22 u5
  have u55 : ¬ P 269 := fun opp => c2581 arg0 opp u22 u8
  have u56 : P 273 := Classical.byContradiction fun opp => c402 u38 u33 u13 u32 u39 u31 u14 u30 u35 u29 u12 u28 u37 u27 u55 u26 u36 u34 opp u25
  have u57 : ¬ P 293 := fun opp => c1434 opp u56 u3
  have u58 : ¬ P 289 := fun opp => c1444 opp u56 u3
  exact c433 u53 u47 u54 u46 u52 u45 u17 u44 u48 u43 u23 u42 u4 u41 u58 u40 u49 u50 u57 u51

private theorem r3185 (P : Nat → Prop)
    (c15 : C15 P)
    (c3178 : C3178 P)
    : C3185 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 7 := fun opp => c15 opp arg0
  exact c3178 arg1 arg0 u0 arg2 arg3

private theorem r3186 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c3002 : C3002 P)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c2943 : C2943 P)
    (c3010 : C3010 P)
    (c3014 : C3014 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c463 : C463 P)
    (c454 : C454 P)
    (c451 : C451 P)
    (c448 : C448 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c494 : C494 P)
    (c1352 : C1352 P)
    (c470 : C470 P)
    (c488 : C488 P)
    (c1295 : C1295 P)
    (c482 : C482 P)
    (c1294 : C1294 P)
    (c479 : C479 P)
    (c485 : C485 P)
    (c471 : C471 P)
    (c467 : C467 P)
    (c465 : C465 P)
    (c473 : C473 P)
    (c1390 : C1390 P)
    (c1293 : C1293 P)
    (c476 : C476 P)
    (c3184 : C3184 P)
    (c464 : C464 P)
    (c1342 : C1342 P)
    (c1458 : C1458 P)
    (c1440 : C1440 P)
    (c1438 : C1438 P)
    (c439 : C439 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1297 : C1297 P)
    (c445 : C445 P)
    (c436 : C436 P)
    (c434 : C434 P)
    (c442 : C442 P)
    (c440 : C440 P)
    (c1296 : C1296 P)
    (c457 : C457 P)
    (c2570 : C2570 P)
    (c433 : C433 P)
    (c916 : C916 P)
    (c3064 : C3064 P)
    (c2571 : C2571 P)
    (c46 : C46 P)
    (c1347 : C1347 P)
    (c1345 : C1345 P)
    (c2970 : C2970 P)
    (c768 : C768 P)
    (c2488 : C2488 P)
    (c1303 : C1303 P)
    (c947 : C947 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
    (c51 : C51 P)
    (c882 : C882 P)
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
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c653 : C653 P)
    (c656 : C656 P)
    (c659 : C659 P)
    (c662 : C662 P)
    (c663 : C663 P)
    (c665 : C665 P)
    (c668 : C668 P)
    (c671 : C671 P)
    (c674 : C674 P)
    (c675 : C675 P)
    (c680 : C680 P)
    (c651 : C651 P)
    (c657 : C657 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c626 : C626 P)
    (c620 : C620 P)
    (c643 : C643 P)
    (c640 : C640 P)
    (c637 : C637 P)
    (c634 : C634 P)
    (c631 : C631 P)
    (c628 : C628 P)
    (c625 : C625 P)
    (c622 : C622 P)
    (c649 : C649 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c776 : C776 P)
    (c3185 : C3185 P)
    (c17 : C17 P)
    (c3107 : C3107 P)
    (c1905 : C1905 P)
    (c1299 : C1299 P)
    (c3139 : C3139 P)
    (c1077 : C1077 P)
    (c1144 : C1144 P)
    (c1183 : C1183 P)
    (c2436 : C2436 P)
    (c2506 : C2506 P)
    (c3135 : C3135 P)
    (c3169 : C3169 P)
    (c3144 : C3144 P)
    (c1300 : C1300 P)
    (c371 : C371 P)
    (c3138 : C3138 P)
    (c875 : C875 P)
    (c935 : C935 P)
    (c1000 : C1000 P)
    (c650 : C650 P)
    (c619 : C619 P)
    (c725 : C725 P)
    (c3045 : C3045 P)
    : C3186 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u4 : ¬ P 307 := fun opp => c3012 opp
  have u5 : ¬ P 311 := fun opp => c3011 opp
  have u6 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u7 : ¬ P 287 := fun opp => c3002 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u10 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u11 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u12 : ¬ P 427 := fun opp => c3010 opp
  have u13 : ¬ P 407 := fun opp => c3014 opp
  have u14 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u15 : P 21 := Classical.byContradiction fun opp => c41 u14 opp
  have u16 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u17 : P 12 := Classical.byContradiction fun opp => c23 u16 opp
  have u18 : ¬ P 294 := fun opp => c463 opp u16 u17 u8 u9 u10
  have u19 : ¬ P 288 := fun opp => c454 opp u16 u17 u8 u9 u10
  have u20 : ¬ P 286 := fun opp => c451 opp u16 u17 u8 u9 u10
  have u21 : ¬ P 284 := fun opp => c448 opp u16 u17 u8 u9 u10
  have u22 : P 23 := Classical.byContradiction fun opp => c42 u15 opp
  have u23 : P 26 := Classical.byContradiction fun opp => c45 u22 opp
  have u24 : P 30 := Classical.byContradiction fun opp => c50 u23 opp
  have u25 : P 31 := Classical.byContradiction fun opp => c57 u24 opp
  have u26 : P 13 := Classical.byContradiction fun opp => c22 u16 opp
  have u27 : P 14 := Classical.byContradiction fun opp => c28 u26 opp
  have u28 : ¬ P 314 := fun opp => c494 opp u26 u27 u8 u6 u11
  have u29 : ¬ P 312 := fun opp => c1352 opp u11 u27
  have u30 : ¬ P 298 := fun opp => c470 opp u26 u27 u8 u6 u11
  have u31 : ¬ P 310 := fun opp => c488 opp u26 u27 u8 u6 u11
  have u32 : ¬ P 297 := fun opp => c1295 arg2 opp u17
  have u33 : ¬ P 306 := fun opp => c482 opp u26 u27 u8 u6 u11
  have u34 : ¬ P 305 := fun opp => c1294 arg2 opp u27
  have u35 : ¬ P 304 := fun opp => c479 opp u26 u27 u8 u6 u11
  have u36 : ¬ P 308 := fun opp => c485 opp u26 u27 u8 u6 u11
  have u37 : ¬ P 299 := fun opp => c471 opp u26 u27 u8 u6 u11
  have u38 : ¬ P 296 := fun opp => c467 opp u26 u27 u8 u6 u11
  have u39 : ¬ P 295 := fun opp => c465 opp u26 u27 u8 u6 u11
  have u40 : ¬ P 300 := fun opp => c473 opp u26 u27 u8 u6 u11
  have u41 : ¬ P 303 := fun opp => c1390 opp u6 u27
  have u42 : ¬ P 309 := fun opp => c1293 arg2 opp u8
  have u43 : ¬ P 302 := fun opp => c476 opp u26 u27 u8 u6 u11
  have u44 : ¬ P 301 := fun opp => c3184 opp arg2 arg3
  have u45 : P 313 := Classical.byContradiction fun opp => c464 u39 u38 u32 u30 u37 u40 u44 u43 u41 u35 u34 u33 u4 u36 u42 u31 u5 u29 opp u28
  have u46 : ¬ P 293 := fun opp => c1342 u45 opp u25
  have u47 : ¬ P 283 := fun opp => c1458 opp u9 u17
  have u48 : ¬ P 291 := fun opp => c1440 opp u9 u17
  have u49 : ¬ P 292 := fun opp => c1438 opp u10 u17
  have u50 : ¬ P 278 := fun opp => c439 opp u16 u17 u8 u9 u10
  have u51 : P 16 := Classical.byContradiction fun opp => c27 u26 opp
  have u52 : P 17 := Classical.byContradiction fun opp => c35 u51 opp
  have u53 : ¬ P 281 := fun opp => c1297 arg2 opp u52
  have u54 : ¬ P 282 := fun opp => c445 opp u16 u17 u8 u9 u10
  have u55 : ¬ P 276 := fun opp => c436 opp u16 u17 u8 u9 u10
  have u56 : ¬ P 275 := fun opp => c434 opp u16 u17 u8 u9 u10
  have u57 : ¬ P 280 := fun opp => c442 opp u16 u17 u8 u9 u10
  have u58 : ¬ P 279 := fun opp => c440 opp u16 u17 u8 u9 u10
  have u59 : ¬ P 285 := fun opp => c1296 arg2 opp u24
  have u60 : ¬ P 290 := fun opp => c457 opp u16 u17 u8 u9 u10
  have u61 : ¬ P 289 := fun opp => c2570 u45 opp u11 u24
  have u62 : P 277 := Classical.byContradiction fun opp => c433 u56 u55 opp u50 u58 u57 u53 u54 u47 u21 u59 u20 u7 u19 u61 u60 u48 u49 u46 u18
  have u63 : ¬ P 425 := fun opp => c916 opp u62 u15
  have u64 : ¬ P 4 := fun opp => c3064 u45 opp
  have u65 : ¬ P 229 := fun opp => c2571 u45 opp u11 u22
  have u66 : P 24 := Classical.byContradiction fun opp => c46 u22 opp
  have u67 : ¬ P 233 := fun opp => c1347 u45 opp u66
  have u68 : ¬ P 249 := fun opp => c1345 u45 opp u25
  have u69 : ¬ P 413 := fun opp => c2970 u45 opp
  have u70 : ¬ P 245 := fun opp => c768 u45 opp
  have u71 : ¬ P 357 := fun opp => c2488 opp arg2 u10 u17
  have u72 : ¬ P 181 := fun opp => c1303 arg2 opp u9
  have u73 : ¬ P 417 := fun opp => c947 opp arg2 u17
  have u74 : ¬ P 2 := fun opp => c3105 opp arg3
  have u75 : ¬ P 234 := fun opp => c1671 opp u22 u74
  have u76 : P 27 := Classical.byContradiction fun opp => c51 u23 opp
  have u77 : ¬ P 432 := fun opp => c882 opp u3 u76
  have u78 : ¬ P 250 := fun opp => c395 opp arg3 u16 u26 u51 u24
  have u79 : ¬ P 246 := fun opp => c389 opp arg3 u16 u26 u51 u24
  have u80 : ¬ P 242 := fun opp => c383 opp arg3 u16 u26 u51 u24
  have u81 : ¬ P 254 := fun opp => c401 opp arg3 u16 u26 u51 u24
  have u82 : ¬ P 238 := fun opp => c377 opp arg3 u16 u26 u51 u24
  have u83 : ¬ P 248 := fun opp => c392 opp arg3 u16 u26 u51 u24
  have u84 : ¬ P 244 := fun opp => c386 opp arg3 u16 u26 u51 u24
  have u85 : ¬ P 240 := fun opp => c380 opp arg3 u16 u26 u51 u24
  have u86 : ¬ P 236 := fun opp => c374 opp arg3 u16 u26 u51 u24
  have u87 : ¬ P 252 := fun opp => c1581 opp u24 u16
  have u88 : ¬ P 403 := fun opp => c997 opp u2 u66
  have u89 : ¬ P 411 := fun opp => c976 opp u2 u66
  have u90 : ¬ P 412 := fun opp => c975 opp u11 u66
  have u91 : ¬ P 416 := fun opp => c653 opp u23 u76 u1 u2 u3
  have u92 : ¬ P 418 := fun opp => c656 opp u23 u76 u1 u2 u3
  have u93 : ¬ P 420 := fun opp => c659 opp u23 u76 u1 u2 u3
  have u94 : ¬ P 422 := fun opp => c662 opp u23 u76 u1 u2 u3
  have u95 : ¬ P 423 := fun opp => c663 opp u23 u76 u1 u2 u3
  have u96 : ¬ P 424 := fun opp => c665 opp u23 u76 u1 u2 u3
  have u97 : ¬ P 426 := fun opp => c668 opp u23 u76 u1 u2 u3
  have u98 : ¬ P 428 := fun opp => c671 opp u23 u76 u1 u2 u3
  have u99 : ¬ P 430 := fun opp => c674 opp u23 u76 u1 u2 u3
  have u100 : ¬ P 431 := fun opp => c675 opp u23 u76 u1 u2 u3
  have u101 : ¬ P 434 := fun opp => c680 opp u23 u76 u1 u2 u3
  have u102 : ¬ P 415 := fun opp => c651 opp u23 u76 u1 u2 u3
  have u103 : ¬ P 419 := fun opp => c657 opp u23 u76 u1 u2 u3
  have u104 : ¬ P 243 := fun opp => c1619 opp u51 u16
  have u105 : ¬ P 251 := fun opp => c1583 opp u51 u16
  have u106 : ¬ P 399 := fun opp => c626 opp u22 u66 u0 u2 u11
  have u107 : ¬ P 395 := fun opp => c620 opp u22 u66 u0 u2 u11
  have u108 : ¬ P 410 := fun opp => c643 opp u22 u66 u0 u2 u11
  have u109 : ¬ P 408 := fun opp => c640 opp u22 u66 u0 u2 u11
  have u110 : ¬ P 406 := fun opp => c637 opp u22 u66 u0 u2 u11
  have u111 : ¬ P 404 := fun opp => c634 opp u22 u66 u0 u2 u11
  have u112 : ¬ P 402 := fun opp => c631 opp u22 u66 u0 u2 u11
  have u113 : ¬ P 400 := fun opp => c628 opp u22 u66 u0 u2 u11
  have u114 : ¬ P 398 := fun opp => c625 opp u22 u66 u0 u2 u11
  have u115 : ¬ P 396 := fun opp => c622 opp u22 u66 u0 u2 u11
  have u116 : ¬ P 414 := fun opp => c649 opp u22 u66 u0 u2 u11
  have u117 : ¬ P 247 := fun opp => c1599 opp u51 u26
  have u118 : ¬ P 235 := fun opp => c1668 opp u26 u16
  have u119 : ¬ P 239 := fun opp => c1642 opp u26 u16
  have u120 : ¬ P 253 := fun opp => c776 arg0 opp
  have u121 : P 8 := Classical.byContradiction fun opp => c3185 opp arg0 arg1 arg3
  have u122 : P 9 := Classical.byContradiction fun opp => c17 u121 opp
  have u123 : ¬ P 3 := fun opp => c3107 opp u121 arg3
  have u124 : ¬ P 177 := fun opp => c1905 opp u121 u64
  have u125 : ¬ P 225 := fun opp => c1299 arg2 opp u121
  have u126 : ¬ P 397 := fun opp => c3139 opp u67 u123 u121 u65 u75
  have u127 : ¬ P 373 := fun opp => c1077 opp arg0 u121
  have u128 : ¬ P 353 := fun opp => c1144 opp arg0 u121
  have u129 : ¬ P 345 := fun opp => c1183 opp u45 u122
  have u130 : ¬ P 409 := fun opp => c2436 opp u45 u11 u122
  have u131 : ¬ P 349 := fun opp => c2506 opp u45 u25 u122
  have u132 : ¬ P 6 := fun opp => c3135 opp u124 u121 u72 arg3
  have u133 : P 7 := Classical.byContradiction fun opp => c3169 u121 opp u67 u65 u125 u75
  have u134 : ¬ P 237 := fun opp => c3144 opp u129 u128 u131 u14
  have u135 : ¬ P 217 := fun opp => c1300 arg2 opp u133
  have u136 : P 241 := Classical.byContradiction fun opp => c371 u118 u86 u134 u82 u119 u85 opp u80 u104 u84 u70 u79 u117 u83 u68 u78 u105 u87 u120 u81
  have u137 : P 221 := Classical.byContradiction fun opp => c3138 u133 u125 u135 opp u67 u121 u65 u75
  have u138 : ¬ P 433 := fun opp => c875 opp u136 u74
  have u139 : ¬ P 421 := fun opp => c935 opp u137 u132
  have u140 : ¬ P 401 := fun opp => c1000 opp u137 u123
  have u141 : P 429 := Classical.byContradiction fun opp => c650 u102 u91 u73 u92 u103 u93 u139 u94 u95 u96 u63 u97 u12 u98 opp u99 u100 u77 u138 u101
  have u142 : P 405 := Classical.byContradiction fun opp => c619 u107 u115 u126 u114 u106 u113 u140 u112 u88 u111 opp u110 u13 u109 u130 u108 u89 u90 u69 u116
  have u143 : ¬ P 361 := fun opp => c725 u141 opp
  exact c3045 u142 u127 u143 u71 u14 u15

private theorem r3187 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c92 : C92 P)
    : C3187 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 62 := fun opp => c3037 opp
  exact c92 arg11 arg6 arg3 arg17 arg8 arg7 arg2 u0 arg1 arg16 arg9 arg13 arg12 arg5 arg4 arg14 arg15 arg0 arg18 arg10

private theorem r3233 (P : Nat → Prop)
    (c3002 : C3002 P)
    (c433 : C433 P)
    : C3233 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 287 := fun opp => c3002 opp
  exact c433 arg6 arg7 arg1 arg10 arg4 arg5 arg9 arg8 arg13 arg15 arg3 arg16 u0 arg17 arg0 arg2 arg12 arg11 arg14 arg18

private theorem r3234 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c434 : C434 P)
    : C3234 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c434 arg0 arg1 arg2 u0 u1 u2

private theorem r3235 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c436 : C436 P)
    : C3235 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c436 arg0 arg2 arg1 u0 u1 u2

private theorem r3236 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c439 : C439 P)
    : C3236 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c439 arg0 arg2 arg1 u0 u1 u2

private theorem r3237 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c440 : C440 P)
    : C3237 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c440 arg0 arg1 arg2 u0 u1 u2

private theorem r3238 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c442 : C442 P)
    : C3238 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c442 arg0 arg2 arg1 u0 u1 u2

private theorem r3239 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c445 : C445 P)
    : C3239 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c445 arg0 arg2 arg1 u0 u1 u2

private theorem r3241 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c448 : C448 P)
    : C3241 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c448 arg0 arg2 arg1 u0 u1 u2

private theorem r3242 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c451 : C451 P)
    : C3242 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c451 arg0 arg2 arg1 u0 u1 u2

private theorem r3243 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c454 : C454 P)
    : C3243 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c454 arg0 arg2 arg1 u0 u1 u2

private theorem r3244 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c457 : C457 P)
    : C3244 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c457 arg0 arg2 arg1 u0 u1 u2

private theorem r3247 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c463 : C463 P)
    : C3247 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  exact c463 arg0 arg1 arg2 u0 u1 u2

private theorem r3248 (P : Nat → Prop)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c464 : C464 P)
    : C3248 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17
  have u0 : ¬ P 307 := fun opp => c3012 opp
  have u1 : ¬ P 311 := fun opp => c3011 opp
  exact c464 arg6 arg7 arg13 arg15 arg8 arg5 arg1 arg2 arg4 arg10 arg11 arg12 u0 arg9 arg3 arg14 u1 arg16 arg0 arg17

private theorem r3249 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c2943 : C2943 P)
    (c465 : C465 P)
    : C3249 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c465 arg0 arg1 arg2 u0 u1 u2

private theorem r3250 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c467 : C467 P)
    : C3250 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c467 arg0 arg1 arg2 u1 u0 u2

theorem deriveD7 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
    (hB11 : B11 P)
    (hB13 : B13 P)
    (hB14 : B14 P)
    (hB15 : B15 P)
    (hB16 : B16 P)
    (hB17 : B17 P)
    (hB18 : B18 P)
    (hB19 : B19 P)
    (hB2 : B2 P)
    (hB20 : B20 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB23 : B23 P)
    (hB25 : B25 P)
    (hB26 : B26 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB32 : B32 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB4 : B4 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB44 : B44 P)
    (hB45 : B45 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB55 : B55 P)
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD4 : D4 P)
    (hD5 : D5 P)
    (hD6 : D6 P)
    : D7 P := by
  have c3171 := r3171 P hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c2999 hD1.c2943 hB0.c20 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hB26.c1183 hD5.c3105 hB37.c1671 hB28.c1277 hB56.c2548 hB1.c46 hB29.c1347 hD6.c3169 hB55.c2507 hB17.c768 hB33.c1492 hB17.c776 hB0.c3 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB36.c1637 hB63.c2839 hB8.c371 hD6.c3144
  have c3172 := r3172 P hD3.c3037 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c20 hB51.c2303 hB51.c2298 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB18.c838 hB51.c2305 hB2.c92
  have c3173 := r3173 P hD2.c3000 hD3.c3009 hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c2999 hD1.c2943 hD3.c3014 hB0.c20 hB0.c22 hB0.c28 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB33.c1498 hD5.c3105 hB0.c3 hB57.c2607 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hD4.c3064 hB57.c2606 hB55.c2487 hB17.c768 hD6.c3164 hB37.c1671 hB28.c1277 hB56.c2548 hB1.c46 hB29.c1347 hD6.c3169 hD6.c3168 c3172 hB0.c13 hB0.c6 hB50.c2276 hB50.c2269 hB0.c43 hB50.c2256 hB49.c2211 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB57.c2604 hB57.c2605 hB33.c1497 hB23.c1078 hB33.c1500 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hD2.c2970 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB22.c997 hB21.c976 hB21.c975 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB54.c2436 hB55.c2484 hD4.c3045 c3171 hB1.c61 hD6.c3170 hB54.c2447 hB54.c2451 hB13.c619
  have c3174 := r3174 P hD2.c2999 hD3.c3009 hD3.c3037 hD2.c3000 hD2.c3003 hD1.c2943 hD5.c3105 hB0.c3 hB48.c2199 hB48.c2191 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c20 hB51.c2303 hB51.c2298 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB0.c22 hB48.c2197 hB48.c2193 hB52.c2344 hB50.c2290 hB50.c2285 hB0.c42 hB48.c2186 hB51.c2312 hB45.c2034 hB45.c2032 hB44.c2018 hB44.c2014 hB51.c2337 hB0.c45 hB18.c821 hB44.c2002 hB48.c2171 hB51.c2306 hD6.c3170 hB2.c92 hB45.c2036 hB61.c2771 hB44.c2021 hD1.c2963 hB44.c2005 hB45.c2039 hB61.c2749 hB4.c216
  have c3175 := r3175 P hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD1.c2943 hD2.c2999 hD2.c3000 hD3.c3037 hD6.c3164 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c20 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hD4.c3064 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB1.c46 hB29.c1347 hB17.c768 hB33.c1492 hB17.c776 hB56.c2548 hB55.c2487 hB28.c1277 hB51.c2303 hB51.c2298 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB37.c1671 hB51.c2312 hB51.c2337 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB0.c43 hB33.c1498 hB33.c1500 hB57.c2607 hB57.c2606 hD6.c3169 hB0.c13 hB33.c1497 hB57.c2605 hB56.c2550 hB57.c2604 hD6.c3168 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB45.c2052 hB45.c2056 hB44.c1993 hB44.c1997 hB45.c2043 hB45.c2046 hB50.c2256 hB50.c2269 hB50.c2276 c3172 c3173 hB45.c2049 hB45.c2059 hB45.c2048 hB45.c2058 hB29.c1349 c3174 hB1.c61 hB36.c1637 hB55.c2516 hB63.c2839 hB8.c371 hD6.c3144 hB26.c1189 hB56.c2525 hB2.c92
  have c3176 := r3176 P hD2.c3000 hD3.c3009 hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c2999 hD1.c2943 hD3.c3014 hB0.c19 hB0.c41 hB0.c42 hB1.c46 hB0.c20 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hB29.c1347 hD2.c2970 hB56.c2548 hB28.c1277 hD5.c3105 hB37.c1671 hB22.c997 hB21.c976 hB21.c975 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB0.c15 hB0.c17 hD5.c3107 hB54.c2440 hD6.c3139 hB54.c2436 hB13.c619 hB16.c739 hB22.c1000 hD5.c3138
  have c3177 := r3177 P hD2.c2999 hD3.c3008 hD2.c3001 hD1.c2944 hD3.c3006 hD3.c3007 hD1.c2943 hD3.c3005 hD2.c3002 hD3.c3011 hD3.c3012 hD3.c3037 hD5.c3133 hD5.c3106 hB0.c20 hD5.c3105 hB0.c3 hB0.c1 hB51.c2303 hB51.c2298 hB0.c23 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB49.c2206 hB0.c42 hB37.c1671 hB51.c2312 hB51.c2337 hB0.c22 hB0.c27 hB0.c35 hB0.c28 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB27.c1244 hB30.c1390 hB33.c1519 hB30.c1352 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB1.c46 hB34.c1565 hB34.c1542 hB10.c457 hB10.c454 hB10.c451 hB9.c448 hB9.c445 hB9.c442 hB9.c439 hB9.c436 hB32.c1458 hB31.c1440 hB31.c1438 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB10.c471 hB10.c465 hB0.c43 hB10.c463 hB9.c440 hB9.c434 hD4.c3061 hD6.c3159 hB10.c495 hB16.c765 hB28.c1271 hB28.c1273 hB28.c1274 hB28.c1275 hB28.c1277 hB56.c2545 hB56.c2546 hB56.c2547 hB56.c2548 hB8.c402 hB31.c1434 hB32.c1444 hD5.c3136 hB9.c433 hB57.c2580 hB10.c464 hB29.c1347 hD4.c3064 hD6.c3162 hB51.c2331 hB52.c2347 hB51.c2333 hB52.c2349 c3176 hB33.c1498 hB57.c2607 hB57.c2606 hD6.c3169 c3175 hB0.c13 hB33.c1497 hB57.c2605 hB57.c2604 hB49.c2249 hB51.c2319 hB62.c2808 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB2.c92 hB50.c2256 hB50.c2269 hB50.c2276 hB18.c831 hB49.c2231 hB2.c123
  have c3178 := r3178 P hD3.c3037 hB0.c20 hB0.c23 hB0.c13 hB0.c6 hB50.c2276 hB50.c2269 hB0.c19 hB0.c41 hB0.c43 hB50.c2256 hB49.c2211 hD5.c3105 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB0.c10 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c8 hB0.c42 hB0.c45 hB62.c2808 hB51.c2319 hB1.c46 hB49.c2249 hD5.c3106 hB51.c2303 hB51.c2298 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB49.c2206 hB51.c2312 hB51.c2337 hB33.c1498 hB57.c2607 hB57.c2606 hB33.c1497 hB57.c2605 hB57.c2604 hB2.c92 hB18.c831 hB49.c2231 hB2.c123
  have c3179 := r3179 P hB0.c19 hB0.c41 hB0.c42 hB1.c46 hB0.c13 hB0.c6 hB47.c2120 hB0.c20 hB0.c22 hB0.c28 hB47.c2131 hB47.c2138 hB0.c27 hB0.c35 hB42.c1904 hB42.c1896 hB0.c45 hB1.c51 hB41.c1882 hB42.c1910 hB42.c1892 hD5.c3105 hB0.c3 hB47.c2143 hB47.c2127 hB42.c1908 hB41.c1890 hB41.c1866 hB41.c1862 hB41.c1847 hB40.c1842 hB0.c23 hB46.c2073 hB41.c1851 hB17.c803 hD5.c3128 hB40.c1817 hB46.c2105 hB46.c2085 hB0.c1 hB1.c50 hB1.c57 hB17.c806 hB40.c1835 hB41.c1877 hB46.c2097 hB46.c2115 hB61.c2760 hB6.c278 hD1.c2954 hB17.c807
  have c3180 := r3180 P hD3.c3005 hB0.c20 hB0.c22 hB0.c27 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB33.c1511 hB33.c1512 hB57.c2609 hB57.c2610 hB8.c371
  have c3181 := r3181 P hD3.c3005 hD1.c2943 hD2.c2999 hD3.c3011 hD3.c3012 hB0.c28 hB30.c1390 hB30.c1352 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB10.c471 hB10.c465 hB29.c1343 hB31.c1398 hB10.c464
  have c3182 := r3182 P hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB42.c1904 hB42.c1896 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB41.c1882 hB41.c1866 hB41.c1862 hB41.c1847 hB40.c1842 hB41.c1851 hB17.c803 hD5.c3128 hD5.c3105 hB0.c3 hB40.c1817 hB1.c50 hB1.c57 hB41.c1857 hB41.c1876 hB60.c2708 hB6.c278
  have c3183 := r3183 P hD1.c2943 hD2.c3001 hD3.c3008 hD3.c3005 hD3.c3011 hD3.c3012 hD3.c3037 hD2.c2999 hD5.c3105 hB0.c3 hB0.c1 hB0.c10 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB0.c8 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB62.c2808 hB51.c2319 hB1.c46 hB49.c2249 hB0.c20 hB0.c22 hB28.c1293 hB0.c28 hB28.c1294 hB0.c23 hB28.c1295 c3181 hB56.c2552 hB28.c1303 hB28.c1298 hD5.c3106 hB51.c2303 hB51.c2298 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB49.c2206 hB51.c2312 hB51.c2337 hB0.c27 hB0.c35 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB30.c1390 hB33.c1519 hB30.c1352 hB34.c1565 hB34.c1542 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB10.c471 hB10.c465 hB0.c43 hB0.c13 hB41.c1890 hB42.c1908 hB42.c1892 hB42.c1910 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB50.c2256 hB50.c2269 hB50.c2276 c3178 hB8.c402 hB55.c2508 hB57.c2581 hB63.c2845 c3180 hB10.c464 hD6.c3144 hB25.c1150 hB55.c2499 hB55.c2500 hB2.c92 hB18.c831 hB46.c2091 hB49.c2231 hB59.c2685 c3179 c3182 hB2.c123 hB33.c1513 hB57.c2572
  have c3184 := r3184 P hD2.c3001 hD3.c3008 hD2.c2999 hD3.c3005 hD2.c3002 hB0.c20 hB0.c22 hB28.c1293 hB0.c28 hB28.c1294 hB0.c23 hB28.c1295 c3181 hB56.c2552 hB28.c1298 hB0.c27 hB0.c35 hB28.c1297 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB28.c1296 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB33.c1519 hB34.c1565 hB34.c1542 hB10.c457 hB10.c454 hB10.c451 hB9.c448 hB9.c445 hB9.c442 hB9.c439 hB9.c436 hB32.c1458 hB31.c1440 hB31.c1438 hB10.c463 hB9.c440 hB9.c434 hB57.c2580 hB57.c2581 hB8.c402 hB31.c1434 hB32.c1444 hB9.c433
  have c3185 := r3185 P hB0.c15 c3178
  have c3186 := r3186 P hD2.c3000 hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c3002 hD2.c2999 hD2.c3001 hD3.c3008 hD1.c2943 hD3.c3010 hD3.c3014 hB0.c19 hB0.c41 hB0.c20 hB0.c23 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB28.c1295 hB10.c482 hB28.c1294 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB28.c1293 hB10.c476 c3184 hB10.c464 hB29.c1342 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB0.c27 hB0.c35 hB28.c1297 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1296 hB10.c457 hB57.c2570 hB9.c433 hB20.c916 hD4.c3064 hB57.c2571 hB1.c46 hB29.c1347 hB29.c1345 hD2.c2970 hB17.c768 hB55.c2488 hB28.c1303 hB21.c947 hD5.c3105 hB37.c1671 hB1.c51 hB19.c882 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB22.c997 hB21.c976 hB21.c975 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB35.c1619 hB35.c1583 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB35.c1599 hB37.c1668 hB36.c1642 hB17.c776 c3185 hB0.c17 hD5.c3107 hB42.c1905 hB28.c1299 hD6.c3139 hB23.c1077 hB25.c1144 hB26.c1183 hB54.c2436 hB55.c2506 hD5.c3135 hD6.c3169 hD6.c3144 hB28.c1300 hB8.c371 hD5.c3138 hB19.c875 hB20.c935 hB22.c1000 hB14.c650 hB13.c619 hB16.c725 hD4.c3045
  have c3187 := r3187 P hD3.c3037 hB2.c92
  have c3233 := r3233 P hD2.c3002 hB9.c433
  have c3234 := r3234 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c434
  have c3235 := r3235 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c436
  have c3236 := r3236 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c439
  have c3237 := r3237 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c440
  have c3238 := r3238 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c442
  have c3239 := r3239 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c445
  have c3241 := r3241 P hD2.c2999 hD2.c3001 hD3.c3008 hB9.c448
  have c3242 := r3242 P hD2.c2999 hD2.c3001 hD3.c3008 hB10.c451
  have c3243 := r3243 P hD2.c2999 hD2.c3001 hD3.c3008 hB10.c454
  have c3244 := r3244 P hD2.c2999 hD2.c3001 hD3.c3008 hB10.c457
  have c3247 := r3247 P hD2.c2999 hD2.c3001 hD3.c3008 hB10.c463
  have c3248 := r3248 P hD3.c3012 hD3.c3011 hB10.c464
  have c3249 := r3249 P hD2.c2999 hD3.c3005 hD1.c2943 hB10.c465
  have c3250 := r3250 P hD3.c3005 hD2.c2999 hD1.c2943 hB10.c467
  exact ⟨c3171, c3172, c3173, c3174, c3175, c3176, c3177, c3178, c3179, c3180, c3181, c3182, c3183, c3184, c3185, c3186, c3187, c3233, c3234, c3235, c3236, c3237, c3238, c3239, c3241, c3242, c3243, c3244, c3247, c3248, c3249, c3250⟩
end E827Upper.Ordinary.RUP
