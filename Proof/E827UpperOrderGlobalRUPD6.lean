module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3139 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c17 : C17 P)
    (c1695 : C1695 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1007 : C1007 P)
    (c1008 : C1008 P)
    (c2449 : C2449 P)
    (c3138 : C3138 P)
    (c1687 : C1687 P)
    (c1698 : C1698 P)
    (c1693 : C1693 P)
    (c1704 : C1704 P)
    (c1712 : C1712 P)
    (c1718 : C1718 P)
    (c1724 : C1724 P)
    (c1730 : C1730 P)
    (c340 : C340 P)
    : C3139 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 9 := Classical.byContradiction fun opp => c17 arg3 opp
  have u3 : ¬ P 227 := fun opp => c1695 opp u1 u2
  have u4 : ¬ P 215 := fun opp => c1732 opp u2 arg3
  have u5 : ¬ P 219 := fun opp => c1720 opp u2 arg3
  have u6 : ¬ P 223 := fun opp => c1709 opp u1 arg3
  have u7 : ¬ P 231 := fun opp => c1683 opp u1 arg3
  have u8 : ¬ P 232 := fun opp => c1679 opp u0 arg3
  have u9 : ¬ P 221 := fun opp => c1007 arg0 opp arg2
  have u10 : ¬ P 217 := fun opp => c1008 arg0 opp arg2
  have u11 : ¬ P 225 := fun opp => c2449 arg0 opp arg3 arg2
  have u12 : ¬ P 7 := fun opp => c3138 opp u11 u10 u9 arg1 arg3 arg4 arg5
  have u13 : ¬ P 230 := fun opp => c1687 opp u2 u12
  have u14 : ¬ P 226 := fun opp => c1698 opp u1 u12
  have u15 : ¬ P 228 := fun opp => c1693 opp u2 u12
  have u16 : ¬ P 224 := fun opp => c1704 opp arg3 u12
  have u17 : ¬ P 222 := fun opp => c1712 opp arg3 u12
  have u18 : ¬ P 220 := fun opp => c1718 opp arg3 u12
  have u19 : ¬ P 218 := fun opp => c1724 opp arg3 u12
  have u20 : ¬ P 216 := fun opp => c1730 opp arg3 u12
  exact c340 u4 u20 u10 u19 u5 u18 u9 u17 u6 u16 u11 u14 u3 u15 arg4 u13 u7 u8 arg1 arg5

private theorem r3140 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2999 : C2999 P)
    (c3009 : C3009 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c2943 : C2943 P)
    (c3014 : C3014 P)
    (c3005 : C3005 P)
    (c3137 : C3137 P)
    (c20 : C20 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c1254 : C1254 P)
    (c3113 : C3113 P)
    (c3136 : C3136 P)
    (c1259 : C1259 P)
    (c1252 : C1252 P)
    (c1132 : C1132 P)
    (c3105 : C3105 P)
    (c1671 : C1671 P)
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
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c1097 : C1097 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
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
    (c17 : C17 P)
    (c1679 : C1679 P)
    (c1683 : C1683 P)
    (c1709 : C1709 P)
    (c1720 : C1720 P)
    (c1732 : C1732 P)
    (c3107 : C3107 P)
    (c3132 : C3132 P)
    (c1077 : C1077 P)
    (c1695 : C1695 P)
    (c1116 : C1116 P)
    (c2478 : C2478 P)
    (c557 : C557 P)
    (c2471 : C2471 P)
    (c2473 : C2473 P)
    (c464 : C464 P)
    (c2970 : C2970 P)
    (c2436 : C2436 P)
    (c3139 : C3139 P)
    (c619 : C619 P)
    (c739 : C739 P)
    (c1000 : C1000 P)
    (c2834 : C2834 P)
    (c3138 : C3138 P)
    (c1687 : C1687 P)
    (c1698 : C1698 P)
    (c1693 : C1693 P)
    (c1704 : C1704 P)
    (c1712 : C1712 P)
    (c1718 : C1718 P)
    (c1724 : C1724 P)
    (c1730 : C1730 P)
    (c340 : C340 P)
    : C3140 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : ¬ P 311 := fun opp => c3011 opp
  have u4 : ¬ P 307 := fun opp => c3012 opp
  have u5 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u6 : ¬ P 407 := fun opp => c3014 opp
  have u7 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u8 : ¬ P 301 := fun opp => c3137 opp arg1 arg2
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u10 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u11 : P 21 := Classical.byContradiction fun opp => c41 u10 opp
  have u12 : P 23 := Classical.byContradiction fun opp => c42 u11 opp
  have u13 : P 26 := Classical.byContradiction fun opp => c45 u12 opp
  have u14 : P 30 := Classical.byContradiction fun opp => c50 u13 opp
  have u15 : ¬ P 289 := fun opp => c1254 arg1 opp u14
  have u16 : P 273 := Classical.byContradiction fun opp => c3113 arg1 opp arg2
  have u17 : ¬ P 297 := fun opp => c3136 opp u16 u15 u9
  have u18 : ¬ P 229 := fun opp => c1259 arg1 opp u13
  have u19 : ¬ P 309 := fun opp => c1252 arg1 opp u14
  have u20 : ¬ P 357 := fun opp => c1132 opp arg1 u1
  have u21 : ¬ P 2 := fun opp => c3105 opp arg2
  have u22 : ¬ P 234 := fun opp => c1671 opp u12 u21
  have u23 : P 31 := Classical.byContradiction fun opp => c57 u14 opp
  have u24 : P 22 := Classical.byContradiction fun opp => c43 u11 opp
  have u25 : P 24 := Classical.byContradiction fun opp => c46 u12 opp
  have u26 : P 27 := Classical.byContradiction fun opp => c51 u13 opp
  have u27 : ¬ P 358 := fun opp => c563 opp u10 u24 u25 u26 u23
  have u28 : ¬ P 374 := fun opp => c587 opp u10 u24 u25 u26 u23
  have u29 : ¬ P 372 := fun opp => c584 opp u10 u24 u25 u26 u23
  have u30 : ¬ P 370 := fun opp => c581 opp u10 u24 u25 u26 u23
  have u31 : ¬ P 368 := fun opp => c578 opp u10 u24 u25 u26 u23
  have u32 : ¬ P 366 := fun opp => c575 opp u10 u24 u25 u26 u23
  have u33 : ¬ P 364 := fun opp => c572 opp u10 u24 u25 u26 u23
  have u34 : ¬ P 362 := fun opp => c569 opp u10 u24 u25 u26 u23
  have u35 : ¬ P 360 := fun opp => c566 opp u10 u24 u25 u26 u23
  have u36 : ¬ P 356 := fun opp => c560 opp u10 u24 u25 u26 u23
  have u37 : ¬ P 363 := fun opp => c1112 opp u26 u24
  have u38 : ¬ P 371 := fun opp => c1086 opp u26 u24
  have u39 : ¬ P 403 := fun opp => c997 opp u2 u25
  have u40 : ¬ P 411 := fun opp => c976 opp u2 u25
  have u41 : ¬ P 412 := fun opp => c975 opp u5 u25
  have u42 : ¬ P 367 := fun opp => c1097 opp u26 u25
  have u43 : P 13 := Classical.byContradiction fun opp => c22 u9 opp
  have u44 : P 14 := Classical.byContradiction fun opp => c28 u43 opp
  have u45 : ¬ P 303 := fun opp => c1390 opp u7 u44
  have u46 : ¬ P 312 := fun opp => c1352 opp u5 u44
  have u47 : ¬ P 355 := fun opp => c1139 opp u25 u24
  have u48 : ¬ P 359 := fun opp => c1128 opp u25 u24
  have u49 : ¬ P 399 := fun opp => c626 opp u12 u25 u0 u2 u5
  have u50 : ¬ P 395 := fun opp => c620 opp u12 u25 u0 u2 u5
  have u51 : ¬ P 410 := fun opp => c643 opp u12 u25 u0 u2 u5
  have u52 : ¬ P 408 := fun opp => c640 opp u12 u25 u0 u2 u5
  have u53 : ¬ P 406 := fun opp => c637 opp u12 u25 u0 u2 u5
  have u54 : ¬ P 404 := fun opp => c634 opp u12 u25 u0 u2 u5
  have u55 : ¬ P 402 := fun opp => c631 opp u12 u25 u0 u2 u5
  have u56 : ¬ P 400 := fun opp => c628 opp u12 u25 u0 u2 u5
  have u57 : ¬ P 398 := fun opp => c625 opp u12 u25 u0 u2 u5
  have u58 : ¬ P 396 := fun opp => c622 opp u12 u25 u0 u2 u5
  have u59 : ¬ P 414 := fun opp => c649 opp u12 u25 u0 u2 u5
  have u60 : ¬ P 314 := fun opp => c494 opp u43 u44 u1 u7 u5
  have u61 : ¬ P 306 := fun opp => c482 opp u43 u44 u1 u7 u5
  have u62 : ¬ P 310 := fun opp => c488 opp u43 u44 u1 u7 u5
  have u63 : ¬ P 302 := fun opp => c476 opp u43 u44 u1 u7 u5
  have u64 : ¬ P 300 := fun opp => c473 opp u43 u44 u1 u7 u5
  have u65 : ¬ P 296 := fun opp => c467 opp u43 u44 u1 u7 u5
  have u66 : ¬ P 308 := fun opp => c485 opp u43 u44 u1 u7 u5
  have u67 : ¬ P 304 := fun opp => c479 opp u43 u44 u1 u7 u5
  have u68 : ¬ P 298 := fun opp => c470 opp u43 u44 u1 u7 u5
  have u69 : ¬ P 299 := fun opp => c471 opp u43 u44 u1 u7 u5
  have u70 : ¬ P 295 := fun opp => c465 opp u43 u44 u1 u7 u5
  have u71 : P 9 := Classical.byContradiction fun opp => c17 arg0 opp
  have u72 : ¬ P 232 := fun opp => c1679 opp u2 arg0
  have u73 : ¬ P 231 := fun opp => c1683 opp u7 arg0
  have u74 : ¬ P 223 := fun opp => c1709 opp u7 arg0
  have u75 : ¬ P 219 := fun opp => c1720 opp u71 arg0
  have u76 : ¬ P 215 := fun opp => c1732 opp u71 arg0
  have u77 : ¬ P 3 := fun opp => c3107 opp arg0 arg2
  have u78 : ¬ P 405 := fun opp => c3132 arg1 opp arg0 arg2
  have u79 : ¬ P 373 := fun opp => c1077 opp u16 arg0
  have u80 : ¬ P 227 := fun opp => c1695 opp u7 u71
  have u81 : ¬ P 361 := fun opp => c1116 opp arg1 u71
  have u82 : ¬ P 365 := fun opp => c2478 opp arg1 u14 u71
  have u83 : P 369 := Classical.byContradiction fun opp => c557 u47 u36 u20 u27 u48 u35 u81 u34 u37 u33 u82 u32 u42 u31 opp u30 u38 u29 u79 u28
  have u84 : ¬ P 233 := fun opp => c2471 u83 arg1 opp u14
  have u85 : ¬ P 305 := fun opp => c2473 u83 opp u14 arg0
  have u86 : P 313 := Classical.byContradiction fun opp => c464 u70 u65 u17 u68 u69 u64 u8 u63 u45 u67 u85 u61 u4 u66 u19 u62 u3 u46 opp u60
  have u87 : ¬ P 413 := fun opp => c2970 u86 opp
  have u88 : ¬ P 409 := fun opp => c2436 opp u86 u5 u71
  have u89 : ¬ P 397 := fun opp => c3139 opp u84 u77 arg0 u18 u22
  have u90 : P 401 := Classical.byContradiction fun opp => c619 u50 u58 u89 u57 u49 u56 opp u55 u39 u54 u78 u53 u6 u52 u88 u51 u40 u41 u87 u59
  have u91 : ¬ P 217 := fun opp => c739 u90 opp
  have u92 : ¬ P 221 := fun opp => c1000 u90 opp u77
  have u93 : ¬ P 225 := fun opp => c2834 u90 opp u12 arg0 u77
  have u94 : ¬ P 7 := fun opp => c3138 opp u93 u91 u92 u84 arg0 u18 u22
  have u95 : ¬ P 230 := fun opp => c1687 opp u71 u94
  have u96 : ¬ P 226 := fun opp => c1698 opp u7 u94
  have u97 : ¬ P 228 := fun opp => c1693 opp u71 u94
  have u98 : ¬ P 224 := fun opp => c1704 opp arg0 u94
  have u99 : ¬ P 222 := fun opp => c1712 opp arg0 u94
  have u100 : ¬ P 220 := fun opp => c1718 opp arg0 u94
  have u101 : ¬ P 218 := fun opp => c1724 opp arg0 u94
  have u102 : ¬ P 216 := fun opp => c1730 opp arg0 u94
  exact c340 u76 u102 u91 u101 u75 u100 u92 u99 u74 u98 u93 u96 u80 u97 u18 u95 u73 u72 u84 u22

private theorem r3141 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c3140 : C3140 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1499 : C1499 P)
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
    (c42 : C42 P)
    (c45 : C45 P)
    (c2319 : C2319 P)
    (c2808 : C2808 P)
    (c92 : C92 P)
    : C3141 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u2 : ¬ P 7 := fun opp => c15 opp u1
  have u3 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u4 : ¬ P 6 := fun opp => c13 opp u1
  have u5 : ¬ P 5 := fun opp => c11 opp u4
  have u6 : ¬ P 4 := fun opp => c8 opp u5
  have u7 : ¬ P 67 := fun opp => c2606 u3 opp u6 u2
  have u8 : ¬ P 2 := fun opp => c3105 opp arg3
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 55 := fun opp => c2349 opp u10 u5
  have u12 : ¬ P 59 := fun opp => c2333 opp u10 u5
  have u13 : ¬ P 56 := fun opp => c2347 opp u8 u5
  have u14 : ¬ P 60 := fun opp => c2331 opp u8 u5
  have u15 : ¬ P 63 := fun opp => c2607 u3 opp u9 u2
  have u16 : ¬ P 71 := fun opp => c1499 u3 opp u1
  have u17 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u18 : ¬ P 69 := fun opp => c2303 opp u17 u10
  have u19 : ¬ P 70 := fun opp => c2298 opp u17 u10
  have u20 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u21 : P 21 := Classical.byContradiction fun opp => c41 u20 opp
  have u22 : ¬ P 61 := fun opp => c2328 opp u21 u8
  have u23 : ¬ P 65 := fun opp => c2316 opp u21 u8
  have u24 : ¬ P 57 := fun opp => c2344 opp u17 u8
  have u25 : ¬ P 73 := fun opp => c2290 opp u17 u8
  have u26 : ¬ P 74 := fun opp => c2285 opp u17 u8
  have u27 : ¬ P 66 := fun opp => c2312 opp u21 u8
  have u28 : ¬ P 58 := fun opp => c2337 opp u17 u8
  have u29 : P 23 := Classical.byContradiction fun opp => c42 u21 opp
  have u30 : P 26 := Classical.byContradiction fun opp => c45 u29 opp
  have u31 : ¬ P 64 := fun opp => c2319 opp arg0 u29
  have u32 : ¬ P 68 := fun opp => c2808 opp arg0 u30 u20
  exact c92 u11 u13 u24 u28 u12 u14 u22 u0 u15 u31 u23 u27 u7 u32 u18 u19 u16 arg1 u25 u26

private theorem r3142 (P : Nat → Prop)
    (c3140 : C3140 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2604 : C2604 P)
    (c20 : C20 P)
    (c23 : C23 P)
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
    (c2605 : C2605 P)
    (c1497 : C1497 P)
    (c3106 : C3106 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
    (c832 : C832 P)
    (c2232 : C2232 P)
    (c123 : C123 P)
    : C3142 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u1 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u2 : ¬ P 6 := fun opp => c13 opp u0
  have u3 : ¬ P 5 := fun opp => c11 opp u2
  have u4 : ¬ P 4 := fun opp => c8 opp u3
  have u5 : ¬ P 87 := fun opp => c2604 u1 opp u4 u0
  have u6 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u7 : P 12 := Classical.byContradiction fun opp => c23 u6 opp
  have u8 : ¬ P 3 := fun opp => c6 opp u2
  have u9 : ¬ P 77 := fun opp => c2276 opp u7 u8
  have u10 : ¬ P 78 := fun opp => c2269 opp u7 u8
  have u11 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u12 : P 21 := Classical.byContradiction fun opp => c41 u11 opp
  have u13 : P 22 := Classical.byContradiction fun opp => c43 u12 opp
  have u14 : ¬ P 82 := fun opp => c2256 opp u13 u8
  have u15 : ¬ P 93 := fun opp => c2211 opp u13 u2
  have u16 : ¬ P 2 := fun opp => c3105 opp arg3
  have u17 : ¬ P 1 := fun opp => c3 opp u16
  have u18 : ¬ P 0 := fun opp => c1 opp u17
  have u19 : ¬ P 75 := fun opp => c2281 opp u18 u2
  have u20 : ¬ P 79 := fun opp => c2265 opp u18 u2
  have u21 : ¬ P 76 := fun opp => c2279 opp u8 u2
  have u22 : ¬ P 80 := fun opp => c2263 opp u8 u2
  have u23 : ¬ P 83 := fun opp => c2605 u1 opp u17 u0
  have u24 : ¬ P 91 := fun opp => c1497 u1 opp u0
  have u25 : ¬ P 81 := fun opp => c3106 opp arg3
  have u26 : ¬ P 85 := fun opp => c2246 opp u7 u18
  have u27 : ¬ P 86 := fun opp => c2242 opp u7 u18
  have u28 : ¬ P 89 := fun opp => c2229 opp u7 u18
  have u29 : ¬ P 90 := fun opp => c2223 opp u7 u18
  have u30 : ¬ P 94 := fun opp => c2206 opp u6 u16
  have u31 : ¬ P 92 := fun opp => c832 opp arg0
  have u32 : ¬ P 88 := fun opp => c2232 opp arg0 u7
  exact c123 u19 u21 u9 u10 u20 u22 u25 u14 u23 arg1 u26 u27 u5 u32 u28 u29 u24 u31 u15 u30

private theorem r3143 (P : Nat → Prop)
    (c3140 : C3140 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2604 : C2604 P)
    (c20 : C20 P)
    (c23 : C23 P)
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
    (c2605 : C2605 P)
    (c1497 : C1497 P)
    (c3106 : C3106 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
    (c831 : C831 P)
    (c2231 : C2231 P)
    (c123 : C123 P)
    : C3143 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u1 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u2 : ¬ P 6 := fun opp => c13 opp u0
  have u3 : ¬ P 5 := fun opp => c11 opp u2
  have u4 : ¬ P 4 := fun opp => c8 opp u3
  have u5 : ¬ P 87 := fun opp => c2604 u1 opp u4 u0
  have u6 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u7 : P 12 := Classical.byContradiction fun opp => c23 u6 opp
  have u8 : ¬ P 3 := fun opp => c6 opp u2
  have u9 : ¬ P 77 := fun opp => c2276 opp u7 u8
  have u10 : ¬ P 78 := fun opp => c2269 opp u7 u8
  have u11 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u12 : P 21 := Classical.byContradiction fun opp => c41 u11 opp
  have u13 : P 22 := Classical.byContradiction fun opp => c43 u12 opp
  have u14 : ¬ P 82 := fun opp => c2256 opp u13 u8
  have u15 : ¬ P 93 := fun opp => c2211 opp u13 u2
  have u16 : ¬ P 2 := fun opp => c3105 opp arg3
  have u17 : ¬ P 1 := fun opp => c3 opp u16
  have u18 : ¬ P 0 := fun opp => c1 opp u17
  have u19 : ¬ P 75 := fun opp => c2281 opp u18 u2
  have u20 : ¬ P 79 := fun opp => c2265 opp u18 u2
  have u21 : ¬ P 76 := fun opp => c2279 opp u8 u2
  have u22 : ¬ P 80 := fun opp => c2263 opp u8 u2
  have u23 : ¬ P 83 := fun opp => c2605 u1 opp u17 u0
  have u24 : ¬ P 91 := fun opp => c1497 u1 opp u0
  have u25 : ¬ P 81 := fun opp => c3106 opp arg3
  have u26 : ¬ P 85 := fun opp => c2246 opp u7 u18
  have u27 : ¬ P 86 := fun opp => c2242 opp u7 u18
  have u28 : ¬ P 89 := fun opp => c2229 opp u7 u18
  have u29 : ¬ P 90 := fun opp => c2223 opp u7 u18
  have u30 : ¬ P 94 := fun opp => c2206 opp u6 u16
  have u31 : ¬ P 92 := fun opp => c831 opp arg0
  have u32 : ¬ P 88 := fun opp => c2231 opp arg0 u7
  exact c123 u19 u21 u9 u10 u20 u22 u25 u14 u23 arg1 u26 u27 u5 u32 u28 u29 u24 u31 u15 u30

private theorem r3144 (P : Nat → Prop)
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
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c760 : C760 P)
    (c1202 : C1202 P)
    (c526 : C526 P)
    : C3144 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 21 := Classical.byContradiction fun opp => c41 arg4 opp
  have u1 : P 23 := Classical.byContradiction fun opp => c42 u0 opp
  have u2 : P 26 := Classical.byContradiction fun opp => c45 u1 opp
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 346 := fun opp => c544 opp arg4 u0 u1 u2 u3
  have u5 : ¬ P 342 := fun opp => c538 opp arg4 u0 u1 u2 u3
  have u6 : ¬ P 354 := fun opp => c556 opp arg4 u0 u1 u2 u3
  have u7 : ¬ P 348 := fun opp => c547 opp arg4 u0 u1 u2 u3
  have u8 : ¬ P 344 := fun opp => c541 opp arg4 u0 u1 u2 u3
  have u9 : ¬ P 340 := fun opp => c535 opp arg4 u0 u1 u2 u3
  have u10 : ¬ P 338 := fun opp => c532 opp arg4 u0 u1 u2 u3
  have u11 : ¬ P 336 := fun opp => c529 opp arg4 u0 u1 u2 u3
  have u12 : ¬ P 350 := fun opp => c550 opp arg4 u0 u1 u2 u3
  have u13 : ¬ P 352 := fun opp => c1156 opp u3 u0
  have u14 : ¬ P 343 := fun opp => c1197 opp u2 u0
  have u15 : ¬ P 351 := fun opp => c1158 opp u2 u0
  have u16 : ¬ P 347 := fun opp => c1178 opp u2 u1
  have u17 : ¬ P 335 := fun opp => c1222 opp u1 u0
  have u18 : ¬ P 339 := fun opp => c1211 opp u1 u0
  have u19 : ¬ P 337 := fun opp => c760 opp arg0
  have u20 : ¬ P 341 := fun opp => c1202 opp arg0 arg4
  exact c526 u17 u11 u19 u10 u18 u9 u20 u5 u14 u8 arg1 u4 u16 u7 arg3 u12 u15 u13 arg2 u6

private theorem r3145 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3143 : C3143 P)
    (c3141 : C3141 P)
    (c3142 : C3142 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c3140 : C3140 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c3113 : C3113 P)
    (c15 : C15 P)
    (c1500 : C1500 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c19 : C19 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c1637 : C1637 P)
    (c2671 : C2671 P)
    (c61 : C61 P)
    (c2475 : C2475 P)
    : C3145 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : ¬ P 72 := fun opp => c3143 opp arg1 arg3 arg4
  have u2 : ¬ P 44 := fun opp => c3141 opp u1 arg3 arg4
  have u3 : ¬ P 52 := fun opp => c3142 opp arg1 arg3 arg4
  have u4 : ¬ P 2 := fun opp => c3105 opp arg4
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 0 := fun opp => c1 opp u5
  have u7 : ¬ P 8 := fun opp => c3140 opp arg3 arg4
  have u8 : ¬ P 6 := fun opp => c13 opp u7
  have u9 : ¬ P 5 := fun opp => c11 opp u8
  have u10 : ¬ P 4 := fun opp => c8 opp u9
  have u11 : ¬ P 35 := fun opp => c2393 opp u6 u10
  have u12 : ¬ P 39 := fun opp => c2385 opp u6 u10
  have u13 : ¬ P 36 := fun opp => c2391 opp u5 u10
  have u14 : ¬ P 40 := fun opp => c2383 opp u5 u10
  have u15 : P 273 := Classical.byContradiction fun opp => c3113 arg3 opp arg4
  have u16 : ¬ P 7 := fun opp => c15 opp u7
  have u17 : ¬ P 51 := fun opp => c1500 u15 opp u16
  have u18 : ¬ P 49 := fun opp => c2362 opp arg4 u6
  have u19 : ¬ P 50 := fun opp => c2359 opp arg4 u6
  have u20 : ¬ P 37 := fun opp => c2388 opp arg4 u5
  have u21 : ¬ P 38 := fun opp => c2386 opp arg4 u5
  have u22 : ¬ P 53 := fun opp => c2353 opp arg4 u5
  have u23 : ¬ P 54 := fun opp => c2351 opp arg4 u5
  have u24 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u25 : ¬ P 41 := fun opp => c2380 opp u24 u5
  have u26 : ¬ P 42 := fun opp => c2378 opp u24 u5
  have u27 : ¬ P 45 := fun opp => c2371 opp u24 u5
  have u28 : ¬ P 46 := fun opp => c2368 opp u24 u5
  have u29 : ¬ P 43 := fun opp => c1637 arg0 opp u4
  have u30 : ¬ P 47 := fun opp => c2671 arg0 opp u4 u9
  have u31 : P 48 := Classical.byContradiction fun opp => c61 u11 u13 u20 u21 u12 u14 u25 u26 u29 u2 u27 u28 u30 opp u18 u19 u17 u3 u22 u23
  exact c2475 arg2 arg0 u31 u0

private theorem r3146 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3037 : C3037 P)
    (c2944 : C2944 P)
    (c3009 : C3009 P)
    (c19 : C19 P)
    (c3113 : C3113 P)
    (c3140 : C3140 P)
    (c2507 : C2507 P)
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
    (c1078 : C1078 P)
    (c560 : C560 P)
    (c575 : C575 P)
    (c578 : C578 P)
    (c569 : C569 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c566 : C566 P)
    (c1112 : C1112 P)
    (c581 : C581 P)
    (c1132 : C1132 P)
    (c1086 : C1086 P)
    (c572 : C572 P)
    (c584 : C584 P)
    (c1116 : C1116 P)
    (c2478 : C2478 P)
    (c557 : C557 P)
    (c1089 : C1089 P)
    (c2470 : C2470 P)
    (c3144 : C3144 P)
    (c2476 : C2476 P)
    (c15 : C15 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1500 : C1500 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1904 : C1904 P)
    (c1896 : C1896 P)
    (c1882 : C1882 P)
    (c1865 : C1865 P)
    (c1861 : C1861 P)
    (c1499 : C1499 P)
    (c1846 : C1846 P)
    (c1841 : C1841 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c3137 : C3137 P)
    (c1254 : C1254 P)
    (c3136 : C3136 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c1252 : C1252 P)
    (c3128 : C3128 P)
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
    (c1817 : C1817 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2186 : C2186 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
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
    (c1156 : C1156 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c28 : C28 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c1599 : C1599 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1001 : C1001 P)
    (c2447 : C2447 P)
    (c3142 : C3142 P)
    (c3143 : C3143 P)
    (c3141 : C3141 P)
    (c3145 : C3145 P)
    (c371 : C371 P)
    (c768 : C768 P)
    (c1614 : C1614 P)
    (c2474 : C2474 P)
    (c2529 : C2529 P)
    (c2662 : C2662 P)
    (c464 : C464 P)
    (c526 : C526 P)
    (c61 : C61 P)
    (c1382 : C1382 P)
    (c2533 : C2533 P)
    (c821 : C821 P)
    (c2171 : C2171 P)
    (c2306 : C2306 P)
    (c2963 : C2963 P)
    (c92 : C92 P)
    (c1833 : C1833 P)
    (c1874 : C1874 P)
    (c2714 : C2714 P)
    (c1850 : C1850 P)
    (c278 : C278 P)
    : C3146 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : ¬ P 307 := fun opp => c3012 opp
  have u6 : ¬ P 62 := fun opp => c3037 opp
  have u7 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u8 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u9 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u10 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg4
  have u11 : ¬ P 8 := fun opp => c3140 opp arg2 arg4
  have u12 : ¬ P 349 := fun opp => c2507 opp u10 arg1 u11
  have u13 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u14 : P 23 := Classical.byContradiction fun opp => c42 u13 opp
  have u15 : P 26 := Classical.byContradiction fun opp => c45 u14 opp
  have u16 : P 27 := Classical.byContradiction fun opp => c51 u15 opp
  have u17 : P 24 := Classical.byContradiction fun opp => c46 u14 opp
  have u18 : ¬ P 367 := fun opp => c1097 opp u16 u17
  have u19 : P 30 := Classical.byContradiction fun opp => c50 u15 opp
  have u20 : P 31 := Classical.byContradiction fun opp => c57 u19 opp
  have u21 : P 22 := Classical.byContradiction fun opp => c43 u13 opp
  have u22 : ¬ P 358 := fun opp => c563 opp u9 u21 u17 u16 u20
  have u23 : ¬ P 374 := fun opp => c587 opp u9 u21 u17 u16 u20
  have u24 : ¬ P 373 := fun opp => c1078 opp u10 u11
  have u25 : ¬ P 356 := fun opp => c560 opp u9 u21 u17 u16 u20
  have u26 : ¬ P 366 := fun opp => c575 opp u9 u21 u17 u16 u20
  have u27 : ¬ P 368 := fun opp => c578 opp u9 u21 u17 u16 u20
  have u28 : ¬ P 362 := fun opp => c569 opp u9 u21 u17 u16 u20
  have u29 : ¬ P 355 := fun opp => c1139 opp u17 u21
  have u30 : ¬ P 359 := fun opp => c1128 opp u17 u21
  have u31 : ¬ P 360 := fun opp => c566 opp u9 u21 u17 u16 u20
  have u32 : ¬ P 363 := fun opp => c1112 opp u16 u21
  have u33 : ¬ P 370 := fun opp => c581 opp u9 u21 u17 u16 u20
  have u34 : ¬ P 357 := fun opp => c1132 opp arg2 u2
  have u35 : ¬ P 371 := fun opp => c1086 opp u16 u21
  have u36 : ¬ P 364 := fun opp => c572 opp u9 u21 u17 u16 u20
  have u37 : ¬ P 372 := fun opp => c584 opp u9 u21 u17 u16 u20
  have u38 : ¬ P 361 := fun opp => c1116 opp arg2 arg1
  have u39 : ¬ P 365 := fun opp => c2478 opp arg2 u19 arg1
  have u40 : P 369 := Classical.byContradiction fun opp => c557 u29 u25 u34 u22 u30 u31 u38 u28 u32 u36 u39 u26 u18 u27 opp u33 u35 u37 u24 u23
  have u41 : ¬ P 353 := fun opp => c1089 u40 opp u8
  have u42 : ¬ P 345 := fun opp => c2470 u40 opp u8 u15
  have u43 : ¬ P 237 := fun opp => c3144 opp u42 u41 u12 u9
  have u44 : ¬ P 111 := fun opp => c2476 u40 opp u19 arg1
  have u45 : ¬ P 7 := fun opp => c15 opp u11
  have u46 : ¬ P 6 := fun opp => c13 opp u11
  have u47 : ¬ P 5 := fun opp => c11 opp u46
  have u48 : ¬ P 4 := fun opp => c8 opp u47
  have u49 : ¬ P 67 := fun opp => c2606 u10 opp u48 u45
  have u50 : ¬ P 2 := fun opp => c3105 opp arg4
  have u51 : ¬ P 1 := fun opp => c3 opp u50
  have u52 : ¬ P 0 := fun opp => c1 opp u51
  have u53 : ¬ P 35 := fun opp => c2393 opp u52 u48
  have u54 : ¬ P 39 := fun opp => c2385 opp u52 u48
  have u55 : ¬ P 175 := fun opp => c1910 opp u48 u11
  have u56 : ¬ P 179 := fun opp => c1892 opp u48 u11
  have u57 : ¬ P 36 := fun opp => c2391 opp u51 u48
  have u58 : ¬ P 40 := fun opp => c2383 opp u51 u48
  have u59 : ¬ P 55 := fun opp => c2349 opp u52 u47
  have u60 : ¬ P 59 := fun opp => c2333 opp u52 u47
  have u61 : ¬ P 56 := fun opp => c2347 opp u50 u47
  have u62 : ¬ P 60 := fun opp => c2331 opp u50 u47
  have u63 : ¬ P 63 := fun opp => c2607 u10 opp u51 u45
  have u64 : ¬ P 51 := fun opp => c1500 u10 opp u45
  have u65 : ¬ P 95 := fun opp => c2199 opp u51 u45
  have u66 : ¬ P 99 := fun opp => c2191 opp u51 u45
  have u67 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u68 : P 13 := Classical.byContradiction fun opp => c22 u67 opp
  have u69 : P 16 := Classical.byContradiction fun opp => c27 u68 opp
  have u70 : P 17 := Classical.byContradiction fun opp => c35 u69 opp
  have u71 : ¬ P 177 := fun opp => c1904 opp u70 u46
  have u72 : ¬ P 178 := fun opp => c1896 opp u70 u46
  have u73 : ¬ P 182 := fun opp => c1882 opp u16 u46
  have u74 : ¬ P 185 := fun opp => c1865 opp u16 u46
  have u75 : ¬ P 186 := fun opp => c1861 opp u16 u46
  have u76 : ¬ P 71 := fun opp => c1499 u10 opp u11
  have u77 : ¬ P 189 := fun opp => c1846 opp u16 u11
  have u78 : ¬ P 190 := fun opp => c1841 opp u16 u11
  have u79 : ¬ P 176 := fun opp => c1908 opp u46 u11
  have u80 : ¬ P 180 := fun opp => c1890 opp u46 u11
  have u81 : ¬ P 301 := fun opp => c3137 opp arg2 arg4
  have u82 : ¬ P 289 := fun opp => c1254 arg2 opp u19
  have u83 : ¬ P 297 := fun opp => c3136 opp u10 u82 u67
  have u84 : ¬ P 249 := fun opp => c1492 u10 opp u1
  have u85 : ¬ P 253 := fun opp => c776 u10 opp
  have u86 : ¬ P 309 := fun opp => c1252 arg2 opp u19
  have u87 : ¬ P 193 := fun opp => c3128 opp arg4
  have u88 : ¬ P 69 := fun opp => c2303 opp u67 u52
  have u89 : ¬ P 70 := fun opp => c2298 opp u67 u52
  have u90 : ¬ P 49 := fun opp => c2362 opp arg4 u52
  have u91 : ¬ P 50 := fun opp => c2359 opp arg4 u52
  have u92 : ¬ P 37 := fun opp => c2388 opp arg4 u51
  have u93 : ¬ P 38 := fun opp => c2386 opp arg4 u51
  have u94 : ¬ P 53 := fun opp => c2353 opp arg4 u51
  have u95 : ¬ P 54 := fun opp => c2351 opp arg4 u51
  have u96 : ¬ P 41 := fun opp => c2380 opp u9 u51
  have u97 : ¬ P 42 := fun opp => c2378 opp u9 u51
  have u98 : ¬ P 45 := fun opp => c2371 opp u9 u51
  have u99 : ¬ P 46 := fun opp => c2368 opp u9 u51
  have u100 : ¬ P 194 := fun opp => c1817 opp u9 u51
  have u101 : ¬ P 61 := fun opp => c2328 opp u13 u50
  have u102 : ¬ P 65 := fun opp => c2316 opp u13 u50
  have u103 : ¬ P 97 := fun opp => c2197 opp u68 u50
  have u104 : ¬ P 98 := fun opp => c2193 opp u68 u50
  have u105 : ¬ P 57 := fun opp => c2344 opp u67 u50
  have u106 : ¬ P 73 := fun opp => c2290 opp u67 u50
  have u107 : ¬ P 74 := fun opp => c2285 opp u67 u50
  have u108 : ¬ P 102 := fun opp => c2186 opp u14 u50
  have u109 : ¬ P 66 := fun opp => c2312 opp u13 u50
  have u110 : ¬ P 58 := fun opp => c2337 opp u67 u50
  have u111 : ¬ P 346 := fun opp => c544 opp u9 u13 u14 u15 u19
  have u112 : ¬ P 342 := fun opp => c538 opp u9 u13 u14 u15 u19
  have u113 : ¬ P 354 := fun opp => c556 opp u9 u13 u14 u15 u19
  have u114 : ¬ P 348 := fun opp => c547 opp u9 u13 u14 u15 u19
  have u115 : ¬ P 344 := fun opp => c541 opp u9 u13 u14 u15 u19
  have u116 : ¬ P 340 := fun opp => c535 opp u9 u13 u14 u15 u19
  have u117 : ¬ P 338 := fun opp => c532 opp u9 u13 u14 u15 u19
  have u118 : ¬ P 336 := fun opp => c529 opp u9 u13 u14 u15 u19
  have u119 : ¬ P 350 := fun opp => c550 opp u9 u13 u14 u15 u19
  have u120 : ¬ P 250 := fun opp => c395 opp arg4 u67 u68 u69 u19
  have u121 : ¬ P 246 := fun opp => c389 opp arg4 u67 u68 u69 u19
  have u122 : ¬ P 242 := fun opp => c383 opp arg4 u67 u68 u69 u19
  have u123 : ¬ P 254 := fun opp => c401 opp arg4 u67 u68 u69 u19
  have u124 : ¬ P 238 := fun opp => c377 opp arg4 u67 u68 u69 u19
  have u125 : ¬ P 248 := fun opp => c392 opp arg4 u67 u68 u69 u19
  have u126 : ¬ P 244 := fun opp => c386 opp arg4 u67 u68 u69 u19
  have u127 : ¬ P 240 := fun opp => c380 opp arg4 u67 u68 u69 u19
  have u128 : ¬ P 236 := fun opp => c374 opp arg4 u67 u68 u69 u19
  have u129 : ¬ P 252 := fun opp => c1581 opp u19 u67
  have u130 : ¬ P 352 := fun opp => c1156 opp u19 u13
  have u131 : ¬ P 343 := fun opp => c1197 opp u15 u13
  have u132 : ¬ P 351 := fun opp => c1158 opp u15 u13
  have u133 : P 14 := Classical.byContradiction fun opp => c28 u68 opp
  have u134 : ¬ P 303 := fun opp => c1390 opp u1 u133
  have u135 : ¬ P 312 := fun opp => c1352 opp u0 u133
  have u136 : ¬ P 243 := fun opp => c1619 opp u69 u67
  have u137 : ¬ P 251 := fun opp => c1583 opp u69 u67
  have u138 : ¬ P 347 := fun opp => c1178 opp u15 u14
  have u139 : ¬ P 335 := fun opp => c1222 opp u14 u13
  have u140 : ¬ P 339 := fun opp => c1211 opp u14 u13
  have u141 : ¬ P 314 := fun opp => c494 opp u68 u133 u2 u1 u0
  have u142 : ¬ P 306 := fun opp => c482 opp u68 u133 u2 u1 u0
  have u143 : ¬ P 310 := fun opp => c488 opp u68 u133 u2 u1 u0
  have u144 : ¬ P 302 := fun opp => c476 opp u68 u133 u2 u1 u0
  have u145 : ¬ P 300 := fun opp => c473 opp u68 u133 u2 u1 u0
  have u146 : ¬ P 296 := fun opp => c467 opp u68 u133 u2 u1 u0
  have u147 : ¬ P 308 := fun opp => c485 opp u68 u133 u2 u1 u0
  have u148 : ¬ P 304 := fun opp => c479 opp u68 u133 u2 u1 u0
  have u149 : ¬ P 298 := fun opp => c470 opp u68 u133 u2 u1 u0
  have u150 : ¬ P 247 := fun opp => c1599 opp u69 u68
  have u151 : ¬ P 299 := fun opp => c471 opp u68 u133 u2 u1 u0
  have u152 : ¬ P 295 := fun opp => c465 opp u68 u133 u2 u1 u0
  have u153 : ¬ P 235 := fun opp => c1668 opp u68 u67
  have u154 : ¬ P 239 := fun opp => c1642 opp u68 u67
  have u155 : ¬ P 184 := fun opp => c1001 arg0 opp u68
  have u156 : ¬ P 84 := fun opp => c2447 arg0 opp u68 arg4
  have u157 : ¬ P 52 := fun opp => c3142 opp u156 arg2 arg4
  have u158 : ¬ P 72 := fun opp => c3143 opp u156 arg2 arg4
  have u159 : ¬ P 44 := fun opp => c3141 opp u158 arg2 arg4
  have u160 : ¬ P 241 := fun opp => c3145 opp u156 u40 arg2 arg4
  have u161 : P 245 := Classical.byContradiction fun opp => c371 u153 u128 u43 u124 u154 u127 u160 u122 u136 u126 opp u121 u150 u125 u84 u120 u137 u129 u85 u123
  have u162 : ¬ P 313 := fun opp => c768 opp u161
  have u163 : ¬ P 47 := fun opp => c1614 u161 opp u47
  have u164 : ¬ P 192 := fun opp => c2474 u40 u161 opp u3
  have u165 : ¬ P 341 := fun opp => c2529 opp u161 u67 u50
  have u166 : ¬ P 43 := fun opp => c2662 u161 opp u52 u47
  have u167 : P 305 := Classical.byContradiction fun opp => c464 u152 u146 u83 u149 u151 u145 u81 u144 u134 u148 opp u142 u5 u147 u86 u143 u4 u135 u162 u141
  have u168 : P 337 := Classical.byContradiction fun opp => c526 u139 u118 opp u117 u140 u116 u165 u112 u131 u115 u42 u111 u138 u114 u12 u119 u132 u130 u41 u113
  have u169 : P 48 := Classical.byContradiction fun opp => c61 u53 u57 u92 u93 u54 u58 u96 u97 u166 u159 u98 u99 u163 opp u90 u91 u64 u157 u94 u95
  have u170 : ¬ P 107 := fun opp => c1382 u167 opp u11
  have u171 : ¬ P 104 := fun opp => c2533 u168 opp u169 arg4
  have u172 : ¬ P 112 := fun opp => c821 opp u169
  have u173 : ¬ P 108 := fun opp => c2171 opp u169 u68
  have u174 : ¬ P 68 := fun opp => c2306 opp u169 u15
  have u175 : P 103 := Classical.byContradiction fun opp => c2963 u14 u65 u66 u171 u44 opp u170 u173 u172 u45 u50 u108 u103 u104
  have u176 : P 64 := Classical.byContradiction fun opp => c92 u59 u61 u105 u110 u60 u62 u101 u6 u63 opp u102 u109 u49 u174 u88 u89 u76 u158 u106 u107
  have u177 : ¬ P 191 := fun opp => c1833 opp u175 u47
  have u178 : ¬ P 183 := fun opp => c1874 opp u175 u7
  have u179 : ¬ P 187 := fun opp => c2714 opp u175 u7 u48
  have u180 : ¬ P 188 := fun opp => c1850 opp u176 u8
  exact c278 u55 u79 u71 u72 u56 u80 arg3 u73 u178 u155 u74 u75 u179 u180 u77 u78 u177 u164 u87 u100

private theorem r3147 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2944 : C2944 P)
    (c3009 : C3009 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3010 : C3010 P)
    (c2943 : C2943 P)
    (c19 : C19 P)
    (c3113 : C3113 P)
    (c3140 : C3140 P)
    (c2507 : C2507 P)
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
    (c1078 : C1078 P)
    (c560 : C560 P)
    (c575 : C575 P)
    (c578 : C578 P)
    (c569 : C569 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c566 : C566 P)
    (c1112 : C1112 P)
    (c581 : C581 P)
    (c1132 : C1132 P)
    (c1086 : C1086 P)
    (c572 : C572 P)
    (c584 : C584 P)
    (c1116 : C1116 P)
    (c2478 : C2478 P)
    (c557 : C557 P)
    (c1089 : C1089 P)
    (c2470 : C2470 P)
    (c3144 : C3144 P)
    (c2476 : C2476 P)
    (c890 : C890 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c6 : C6 P)
    (c2122 : C2122 P)
    (c2120 : C2120 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c2131 : C2131 P)
    (c2138 : C2138 P)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c15 : C15 P)
    (c1500 : C1500 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c3137 : C3137 P)
    (c1254 : C1254 P)
    (c3136 : C3136 P)
    (c1496 : C1496 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c1252 : C1252 P)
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
    (c2108 : C2108 P)
    (c2105 : C2105 P)
    (c2089 : C2089 P)
    (c2085 : C2085 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2066 : C2066 P)
    (c2186 : C2186 P)
    (c882 : C882 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
    (c27 : C27 P)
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
    (c1156 : C1156 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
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
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c1599 : C1599 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c2407 : C2407 P)
    (c2417 : C2417 P)
    (c2436 : C2436 P)
    (c464 : C464 P)
    (c948 : C948 P)
    (c1382 : C1382 P)
    (c650 : C650 P)
    (c939 : C939 P)
    (c2425 : C2425 P)
    (c3142 : C3142 P)
    (c3143 : C3143 P)
    (c3145 : C3145 P)
    (c3141 : C3141 P)
    (c371 : C371 P)
    (c1609 : C1609 P)
    (c1614 : C1614 P)
    (c2529 : C2529 P)
    (c2662 : C2662 P)
    (c526 : C526 P)
    (c61 : C61 P)
    (c2533 : C2533 P)
    (c817 : C817 P)
    (c821 : C821 P)
    (c2093 : C2093 P)
    (c2171 : C2171 P)
    (c2963 : C2963 P)
    (c2114 : C2114 P)
    (c2761 : C2761 P)
    (c185 : C185 P)
    : C3147 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u4 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u5 : ¬ P 311 := fun opp => c3011 opp
  have u6 : ¬ P 307 := fun opp => c3012 opp
  have u7 : ¬ P 427 := fun opp => c3010 opp
  have u8 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u9 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u10 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u11 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u12 : ¬ P 349 := fun opp => c2507 opp u10 arg1 u11
  have u13 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u14 : P 23 := Classical.byContradiction fun opp => c42 u13 opp
  have u15 : P 26 := Classical.byContradiction fun opp => c45 u14 opp
  have u16 : P 27 := Classical.byContradiction fun opp => c51 u15 opp
  have u17 : P 24 := Classical.byContradiction fun opp => c46 u14 opp
  have u18 : ¬ P 367 := fun opp => c1097 opp u16 u17
  have u19 : P 30 := Classical.byContradiction fun opp => c50 u15 opp
  have u20 : P 31 := Classical.byContradiction fun opp => c57 u19 opp
  have u21 : P 22 := Classical.byContradiction fun opp => c43 u13 opp
  have u22 : ¬ P 358 := fun opp => c563 opp u9 u21 u17 u16 u20
  have u23 : ¬ P 374 := fun opp => c587 opp u9 u21 u17 u16 u20
  have u24 : ¬ P 373 := fun opp => c1078 opp u10 u11
  have u25 : ¬ P 356 := fun opp => c560 opp u9 u21 u17 u16 u20
  have u26 : ¬ P 366 := fun opp => c575 opp u9 u21 u17 u16 u20
  have u27 : ¬ P 368 := fun opp => c578 opp u9 u21 u17 u16 u20
  have u28 : ¬ P 362 := fun opp => c569 opp u9 u21 u17 u16 u20
  have u29 : ¬ P 355 := fun opp => c1139 opp u17 u21
  have u30 : ¬ P 359 := fun opp => c1128 opp u17 u21
  have u31 : ¬ P 360 := fun opp => c566 opp u9 u21 u17 u16 u20
  have u32 : ¬ P 363 := fun opp => c1112 opp u16 u21
  have u33 : ¬ P 370 := fun opp => c581 opp u9 u21 u17 u16 u20
  have u34 : ¬ P 357 := fun opp => c1132 opp arg2 u2
  have u35 : ¬ P 371 := fun opp => c1086 opp u16 u21
  have u36 : ¬ P 364 := fun opp => c572 opp u9 u21 u17 u16 u20
  have u37 : ¬ P 372 := fun opp => c584 opp u9 u21 u17 u16 u20
  have u38 : ¬ P 361 := fun opp => c1116 opp arg2 arg1
  have u39 : ¬ P 365 := fun opp => c2478 opp arg2 u19 arg1
  have u40 : P 369 := Classical.byContradiction fun opp => c557 u29 u25 u34 u22 u30 u31 u38 u28 u32 u36 u39 u26 u18 u27 opp u33 u35 u37 u24 u23
  have u41 : ¬ P 353 := fun opp => c1089 u40 opp u4
  have u42 : ¬ P 345 := fun opp => c2470 u40 opp u4 u15
  have u43 : ¬ P 237 := fun opp => c3144 opp u42 u41 u12 u9
  have u44 : ¬ P 111 := fun opp => c2476 u40 opp u19 arg1
  have u45 : ¬ P 429 := fun opp => c890 opp u40 u17
  have u46 : ¬ P 2 := fun opp => c3105 opp arg3
  have u47 : ¬ P 1 := fun opp => c3 opp u46
  have u48 : ¬ P 0 := fun opp => c1 opp u47
  have u49 : ¬ P 6 := fun opp => c13 opp u11
  have u50 : ¬ P 5 := fun opp => c11 opp u49
  have u51 : ¬ P 4 := fun opp => c8 opp u50
  have u52 : ¬ P 35 := fun opp => c2393 opp u48 u51
  have u53 : ¬ P 39 := fun opp => c2385 opp u48 u51
  have u54 : ¬ P 36 := fun opp => c2391 opp u47 u51
  have u55 : ¬ P 40 := fun opp => c2383 opp u47 u51
  have u56 : ¬ P 3 := fun opp => c6 opp u49
  have u57 : ¬ P 121 := fun opp => c2122 opp u17 u56
  have u58 : ¬ P 122 := fun opp => c2120 opp u17 u56
  have u59 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u60 : P 13 := Classical.byContradiction fun opp => c22 u59 opp
  have u61 : P 14 := Classical.byContradiction fun opp => c28 u60 opp
  have u62 : ¬ P 118 := fun opp => c2131 opp u61 u56
  have u63 : ¬ P 117 := fun opp => c2138 opp u61 u56
  have u64 : ¬ P 116 := fun opp => c2141 opp u56 u11
  have u65 : ¬ P 120 := fun opp => c2125 opp u56 u11
  have u66 : ¬ P 7 := fun opp => c15 opp u11
  have u67 : ¬ P 51 := fun opp => c1500 u10 opp u66
  have u68 : ¬ P 95 := fun opp => c2199 opp u47 u66
  have u69 : ¬ P 99 := fun opp => c2191 opp u47 u66
  have u70 : ¬ P 115 := fun opp => c2143 opp u47 u11
  have u71 : ¬ P 119 := fun opp => c2127 opp u47 u11
  have u72 : ¬ P 301 := fun opp => c3137 opp arg2 arg3
  have u73 : ¬ P 289 := fun opp => c1254 arg2 opp u19
  have u74 : ¬ P 297 := fun opp => c3136 opp u10 u73 u59
  have u75 : ¬ P 133 := fun opp => c1496 u10 opp u21
  have u76 : ¬ P 249 := fun opp => c1492 u10 opp u1
  have u77 : ¬ P 253 := fun opp => c776 u10 opp
  have u78 : ¬ P 309 := fun opp => c1252 arg2 opp u19
  have u79 : ¬ P 49 := fun opp => c2362 opp arg3 u48
  have u80 : ¬ P 50 := fun opp => c2359 opp arg3 u48
  have u81 : ¬ P 37 := fun opp => c2388 opp arg3 u47
  have u82 : ¬ P 38 := fun opp => c2386 opp arg3 u47
  have u83 : ¬ P 53 := fun opp => c2353 opp arg3 u47
  have u84 : ¬ P 54 := fun opp => c2351 opp arg3 u47
  have u85 : ¬ P 41 := fun opp => c2380 opp u9 u47
  have u86 : ¬ P 42 := fun opp => c2378 opp u9 u47
  have u87 : ¬ P 45 := fun opp => c2371 opp u9 u47
  have u88 : ¬ P 46 := fun opp => c2368 opp u9 u47
  have u89 : ¬ P 125 := fun opp => c2108 opp u61 u47
  have u90 : ¬ P 126 := fun opp => c2105 opp u61 u47
  have u91 : ¬ P 129 := fun opp => c2089 opp u61 u47
  have u92 : ¬ P 130 := fun opp => c2085 opp u61 u47
  have u93 : ¬ P 97 := fun opp => c2197 opp u60 u46
  have u94 : ¬ P 98 := fun opp => c2193 opp u60 u46
  have u95 : ¬ P 134 := fun opp => c2066 opp u60 u46
  have u96 : ¬ P 102 := fun opp => c2186 opp u14 u46
  have u97 : ¬ P 432 := fun opp => c882 opp u3 u16
  have u98 : ¬ P 346 := fun opp => c544 opp u9 u13 u14 u15 u19
  have u99 : ¬ P 342 := fun opp => c538 opp u9 u13 u14 u15 u19
  have u100 : ¬ P 354 := fun opp => c556 opp u9 u13 u14 u15 u19
  have u101 : ¬ P 348 := fun opp => c547 opp u9 u13 u14 u15 u19
  have u102 : ¬ P 344 := fun opp => c541 opp u9 u13 u14 u15 u19
  have u103 : ¬ P 340 := fun opp => c535 opp u9 u13 u14 u15 u19
  have u104 : ¬ P 338 := fun opp => c532 opp u9 u13 u14 u15 u19
  have u105 : ¬ P 336 := fun opp => c529 opp u9 u13 u14 u15 u19
  have u106 : ¬ P 350 := fun opp => c550 opp u9 u13 u14 u15 u19
  have u107 : P 16 := Classical.byContradiction fun opp => c27 u60 opp
  have u108 : ¬ P 250 := fun opp => c395 opp arg3 u59 u60 u107 u19
  have u109 : ¬ P 246 := fun opp => c389 opp arg3 u59 u60 u107 u19
  have u110 : ¬ P 242 := fun opp => c383 opp arg3 u59 u60 u107 u19
  have u111 : ¬ P 254 := fun opp => c401 opp arg3 u59 u60 u107 u19
  have u112 : ¬ P 238 := fun opp => c377 opp arg3 u59 u60 u107 u19
  have u113 : ¬ P 248 := fun opp => c392 opp arg3 u59 u60 u107 u19
  have u114 : ¬ P 244 := fun opp => c386 opp arg3 u59 u60 u107 u19
  have u115 : ¬ P 240 := fun opp => c380 opp arg3 u59 u60 u107 u19
  have u116 : ¬ P 236 := fun opp => c374 opp arg3 u59 u60 u107 u19
  have u117 : ¬ P 252 := fun opp => c1581 opp u19 u59
  have u118 : ¬ P 352 := fun opp => c1156 opp u19 u13
  have u119 : ¬ P 343 := fun opp => c1197 opp u15 u13
  have u120 : ¬ P 351 := fun opp => c1158 opp u15 u13
  have u121 : ¬ P 416 := fun opp => c653 opp u15 u16 u0 u4 u3
  have u122 : ¬ P 418 := fun opp => c656 opp u15 u16 u0 u4 u3
  have u123 : ¬ P 420 := fun opp => c659 opp u15 u16 u0 u4 u3
  have u124 : ¬ P 422 := fun opp => c662 opp u15 u16 u0 u4 u3
  have u125 : ¬ P 423 := fun opp => c663 opp u15 u16 u0 u4 u3
  have u126 : ¬ P 424 := fun opp => c665 opp u15 u16 u0 u4 u3
  have u127 : ¬ P 426 := fun opp => c668 opp u15 u16 u0 u4 u3
  have u128 : ¬ P 428 := fun opp => c671 opp u15 u16 u0 u4 u3
  have u129 : ¬ P 430 := fun opp => c674 opp u15 u16 u0 u4 u3
  have u130 : ¬ P 431 := fun opp => c675 opp u15 u16 u0 u4 u3
  have u131 : ¬ P 434 := fun opp => c680 opp u15 u16 u0 u4 u3
  have u132 : ¬ P 415 := fun opp => c651 opp u15 u16 u0 u4 u3
  have u133 : ¬ P 419 := fun opp => c657 opp u15 u16 u0 u4 u3
  have u134 : ¬ P 303 := fun opp => c1390 opp u1 u61
  have u135 : ¬ P 312 := fun opp => c1352 opp u8 u61
  have u136 : ¬ P 243 := fun opp => c1619 opp u107 u59
  have u137 : ¬ P 251 := fun opp => c1583 opp u107 u59
  have u138 : ¬ P 347 := fun opp => c1178 opp u15 u14
  have u139 : ¬ P 335 := fun opp => c1222 opp u14 u13
  have u140 : ¬ P 339 := fun opp => c1211 opp u14 u13
  have u141 : ¬ P 314 := fun opp => c494 opp u60 u61 u2 u1 u8
  have u142 : ¬ P 306 := fun opp => c482 opp u60 u61 u2 u1 u8
  have u143 : ¬ P 310 := fun opp => c488 opp u60 u61 u2 u1 u8
  have u144 : ¬ P 302 := fun opp => c476 opp u60 u61 u2 u1 u8
  have u145 : ¬ P 300 := fun opp => c473 opp u60 u61 u2 u1 u8
  have u146 : ¬ P 296 := fun opp => c467 opp u60 u61 u2 u1 u8
  have u147 : ¬ P 308 := fun opp => c485 opp u60 u61 u2 u1 u8
  have u148 : ¬ P 304 := fun opp => c479 opp u60 u61 u2 u1 u8
  have u149 : ¬ P 298 := fun opp => c470 opp u60 u61 u2 u1 u8
  have u150 : ¬ P 247 := fun opp => c1599 opp u107 u60
  have u151 : ¬ P 299 := fun opp => c471 opp u60 u61 u2 u1 u8
  have u152 : ¬ P 295 := fun opp => c465 opp u60 u61 u2 u1 u8
  have u153 : ¬ P 235 := fun opp => c1668 opp u60 u59
  have u154 : ¬ P 239 := fun opp => c1642 opp u60 u59
  have u155 : ¬ P 433 := fun opp => c2407 opp arg0 u3 u19
  have u156 : ¬ P 425 := fun opp => c2417 opp arg0 u19 u4
  have u157 : ¬ P 313 := fun opp => c2436 arg0 opp u8 arg1
  have u158 : P 305 := Classical.byContradiction fun opp => c464 u152 u146 u74 u149 u151 u145 u72 u144 u134 u148 opp u142 u6 u147 u78 u143 u5 u135 u157 u141
  have u159 : ¬ P 417 := fun opp => c948 opp u158 u10
  have u160 : ¬ P 107 := fun opp => c1382 u158 opp u11
  have u161 : P 421 := Classical.byContradiction fun opp => c650 u132 u121 u159 u122 u133 u123 opp u124 u125 u126 u156 u127 u7 u128 u45 u129 u130 u97 u155 u131
  have u162 : ¬ P 124 := fun opp => c939 u161 opp u60
  have u163 : ¬ P 84 := fun opp => c2425 u161 opp u60 arg3
  have u164 : ¬ P 52 := fun opp => c3142 opp u163 arg2 arg3
  have u165 : ¬ P 72 := fun opp => c3143 opp u163 arg2 arg3
  have u166 : ¬ P 241 := fun opp => c3145 opp u163 u40 arg2 arg3
  have u167 : ¬ P 44 := fun opp => c3141 opp u165 arg2 arg3
  have u168 : P 245 := Classical.byContradiction fun opp => c371 u153 u116 u43 u112 u154 u115 u166 u110 u136 u114 opp u109 u150 u113 u76 u108 u137 u117 u77 u111
  have u169 : ¬ P 131 := fun opp => c1609 u168 opp arg1
  have u170 : ¬ P 47 := fun opp => c1614 u168 opp u50
  have u171 : ¬ P 341 := fun opp => c2529 opp u168 u59 u46
  have u172 : ¬ P 43 := fun opp => c2662 u168 opp u48 u50
  have u173 : P 337 := Classical.byContradiction fun opp => c526 u139 u105 opp u104 u140 u103 u171 u99 u119 u102 u42 u98 u138 u101 u12 u106 u120 u118 u41 u100
  have u174 : P 48 := Classical.byContradiction fun opp => c61 u52 u54 u81 u82 u53 u55 u85 u86 u172 u167 u87 u88 u170 opp u79 u80 u67 u164 u83 u84
  have u175 : ¬ P 104 := fun opp => c2533 u173 opp u174 arg3
  have u176 : ¬ P 132 := fun opp => c817 opp u174
  have u177 : ¬ P 112 := fun opp => c821 opp u174
  have u178 : ¬ P 128 := fun opp => c2093 opp u174 u61
  have u179 : ¬ P 108 := fun opp => c2171 opp u174 u60
  have u180 : P 103 := Classical.byContradiction fun opp => c2963 u14 u68 u69 u175 u44 opp u160 u179 u177 u66 u46 u96 u93 u94
  have u181 : ¬ P 123 := fun opp => c2114 opp u180 u8
  have u182 : ¬ P 127 := fun opp => c2761 opp u180 u8 u47
  exact c185 u70 u64 u63 u62 u71 u65 u57 u58 u181 u162 u89 u90 u182 u178 u91 u92 u169 u176 u75 u95

private theorem r3148 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3009 : C3009 P)
    (c3037 : C3037 P)
    (c3000 : C3000 P)
    (c19 : C19 P)
    (c3113 : C3113 P)
    (c3140 : C3140 P)
    (c2507 : C2507 P)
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
    (c1078 : C1078 P)
    (c560 : C560 P)
    (c575 : C575 P)
    (c578 : C578 P)
    (c569 : C569 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c566 : C566 P)
    (c1112 : C1112 P)
    (c581 : C581 P)
    (c1132 : C1132 P)
    (c1086 : C1086 P)
    (c572 : C572 P)
    (c584 : C584 P)
    (c1116 : C1116 P)
    (c2478 : C2478 P)
    (c557 : C557 P)
    (c1089 : C1089 P)
    (c2470 : C2470 P)
    (c3144 : C3144 P)
    (c15 : C15 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1499 : C1499 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c20 : C20 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c967 : C967 P)
    (c971 : C971 P)
    (c371 : C371 P)
    (c968 : C968 P)
    (c3145 : C3145 P)
    (c92 : C92 P)
    (c2248 : C2248 P)
    : C3148 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : ¬ P 62 := fun opp => c3037 opp
  have u4 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u5 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u6 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u7 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u8 : ¬ P 349 := fun opp => c2507 opp u6 arg1 u7
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u5 opp
  have u10 : P 23 := Classical.byContradiction fun opp => c42 u9 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u10 opp
  have u12 : P 27 := Classical.byContradiction fun opp => c51 u11 opp
  have u13 : P 24 := Classical.byContradiction fun opp => c46 u10 opp
  have u14 : ¬ P 367 := fun opp => c1097 opp u12 u13
  have u15 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u16 : P 31 := Classical.byContradiction fun opp => c57 u15 opp
  have u17 : P 22 := Classical.byContradiction fun opp => c43 u9 opp
  have u18 : ¬ P 358 := fun opp => c563 opp u5 u17 u13 u12 u16
  have u19 : ¬ P 374 := fun opp => c587 opp u5 u17 u13 u12 u16
  have u20 : ¬ P 373 := fun opp => c1078 opp u6 u7
  have u21 : ¬ P 356 := fun opp => c560 opp u5 u17 u13 u12 u16
  have u22 : ¬ P 366 := fun opp => c575 opp u5 u17 u13 u12 u16
  have u23 : ¬ P 368 := fun opp => c578 opp u5 u17 u13 u12 u16
  have u24 : ¬ P 362 := fun opp => c569 opp u5 u17 u13 u12 u16
  have u25 : ¬ P 355 := fun opp => c1139 opp u13 u17
  have u26 : ¬ P 359 := fun opp => c1128 opp u13 u17
  have u27 : ¬ P 360 := fun opp => c566 opp u5 u17 u13 u12 u16
  have u28 : ¬ P 363 := fun opp => c1112 opp u12 u17
  have u29 : ¬ P 370 := fun opp => c581 opp u5 u17 u13 u12 u16
  have u30 : ¬ P 357 := fun opp => c1132 opp arg2 u1
  have u31 : ¬ P 371 := fun opp => c1086 opp u12 u17
  have u32 : ¬ P 364 := fun opp => c572 opp u5 u17 u13 u12 u16
  have u33 : ¬ P 372 := fun opp => c584 opp u5 u17 u13 u12 u16
  have u34 : ¬ P 361 := fun opp => c1116 opp arg2 arg1
  have u35 : ¬ P 365 := fun opp => c2478 opp arg2 u15 arg1
  have u36 : P 369 := Classical.byContradiction fun opp => c557 u25 u21 u30 u18 u26 u27 u34 u24 u28 u32 u35 u22 u14 u23 opp u29 u31 u33 u20 u19
  have u37 : ¬ P 353 := fun opp => c1089 u36 opp u2
  have u38 : ¬ P 345 := fun opp => c2470 u36 opp u2 u11
  have u39 : ¬ P 237 := fun opp => c3144 opp u38 u37 u8 u5
  have u40 : ¬ P 7 := fun opp => c15 opp u7
  have u41 : ¬ P 6 := fun opp => c13 opp u7
  have u42 : ¬ P 5 := fun opp => c11 opp u41
  have u43 : ¬ P 4 := fun opp => c8 opp u42
  have u44 : ¬ P 67 := fun opp => c2606 u6 opp u43 u40
  have u45 : ¬ P 2 := fun opp => c3105 opp arg3
  have u46 : ¬ P 1 := fun opp => c3 opp u45
  have u47 : ¬ P 0 := fun opp => c1 opp u46
  have u48 : ¬ P 55 := fun opp => c2349 opp u47 u42
  have u49 : ¬ P 59 := fun opp => c2333 opp u47 u42
  have u50 : ¬ P 56 := fun opp => c2347 opp u45 u42
  have u51 : ¬ P 60 := fun opp => c2331 opp u45 u42
  have u52 : ¬ P 63 := fun opp => c2607 u6 opp u46 u40
  have u53 : ¬ P 71 := fun opp => c1499 u6 opp u7
  have u54 : ¬ P 249 := fun opp => c1492 u6 opp u0
  have u55 : ¬ P 253 := fun opp => c776 u6 opp
  have u56 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u57 : ¬ P 69 := fun opp => c2303 opp u56 u47
  have u58 : ¬ P 70 := fun opp => c2298 opp u56 u47
  have u59 : ¬ P 61 := fun opp => c2328 opp u9 u45
  have u60 : ¬ P 65 := fun opp => c2316 opp u9 u45
  have u61 : ¬ P 57 := fun opp => c2344 opp u56 u45
  have u62 : ¬ P 73 := fun opp => c2290 opp u56 u45
  have u63 : ¬ P 74 := fun opp => c2285 opp u56 u45
  have u64 : ¬ P 66 := fun opp => c2312 opp u9 u45
  have u65 : ¬ P 58 := fun opp => c2337 opp u56 u45
  have u66 : P 13 := Classical.byContradiction fun opp => c22 u56 opp
  have u67 : P 16 := Classical.byContradiction fun opp => c27 u66 opp
  have u68 : ¬ P 250 := fun opp => c395 opp arg3 u56 u66 u67 u15
  have u69 : ¬ P 246 := fun opp => c389 opp arg3 u56 u66 u67 u15
  have u70 : ¬ P 242 := fun opp => c383 opp arg3 u56 u66 u67 u15
  have u71 : ¬ P 254 := fun opp => c401 opp arg3 u56 u66 u67 u15
  have u72 : ¬ P 238 := fun opp => c377 opp arg3 u56 u66 u67 u15
  have u73 : ¬ P 248 := fun opp => c392 opp arg3 u56 u66 u67 u15
  have u74 : ¬ P 244 := fun opp => c386 opp arg3 u56 u66 u67 u15
  have u75 : ¬ P 240 := fun opp => c380 opp arg3 u56 u66 u67 u15
  have u76 : ¬ P 236 := fun opp => c374 opp arg3 u56 u66 u67 u15
  have u77 : ¬ P 252 := fun opp => c1581 opp u15 u56
  have u78 : ¬ P 243 := fun opp => c1619 opp u67 u56
  have u79 : ¬ P 251 := fun opp => c1583 opp u67 u56
  have u80 : ¬ P 247 := fun opp => c1599 opp u67 u66
  have u81 : ¬ P 235 := fun opp => c1668 opp u66 u56
  have u82 : ¬ P 239 := fun opp => c1642 opp u66 u56
  have u83 : ¬ P 245 := fun opp => c967 arg0 opp u42
  have u84 : ¬ P 68 := fun opp => c971 arg0 opp arg3
  have u85 : P 241 := Classical.byContradiction fun opp => c371 u81 u76 u39 u72 u82 u75 opp u70 u78 u74 u83 u69 u80 u73 u54 u68 u79 u77 u55 u71
  have u86 : ¬ P 72 := fun opp => c968 arg0 u85 opp
  have u87 : P 84 := Classical.byContradiction fun opp => c3145 u85 opp u36 arg2 arg3
  have u88 : P 64 := Classical.byContradiction fun opp => c92 u48 u50 u61 u65 u49 u51 u59 u3 u52 opp u60 u64 u44 u84 u57 u58 u53 u86 u62 u63
  exact c2248 u87 u88 u4

private theorem r3149 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3000 : C3000 P)
    (c3037 : C3037 P)
    (c3140 : C3140 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1500 : C1500 P)
    (c1499 : C1499 P)
    (c20 : C20 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c19 : C19 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c41 : C41 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c1637 : C1637 P)
    (c2475 : C2475 P)
    (c2671 : C2671 P)
    (c3145 : C3145 P)
    (c2248 : C2248 P)
    (c2249 : C2249 P)
    (c61 : C61 P)
    (c838 : C838 P)
    (c2305 : C2305 P)
    (c92 : C92 P)
    : C3149 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u2 : ¬ P 62 := fun opp => c3037 opp
  have u3 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u4 : ¬ P 7 := fun opp => c15 opp u3
  have u5 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u6 : ¬ P 6 := fun opp => c13 opp u3
  have u7 : ¬ P 5 := fun opp => c11 opp u6
  have u8 : ¬ P 4 := fun opp => c8 opp u7
  have u9 : ¬ P 67 := fun opp => c2606 u5 opp u8 u4
  have u10 : ¬ P 2 := fun opp => c3105 opp arg3
  have u11 : ¬ P 1 := fun opp => c3 opp u10
  have u12 : ¬ P 0 := fun opp => c1 opp u11
  have u13 : ¬ P 35 := fun opp => c2393 opp u12 u8
  have u14 : ¬ P 39 := fun opp => c2385 opp u12 u8
  have u15 : ¬ P 36 := fun opp => c2391 opp u11 u8
  have u16 : ¬ P 40 := fun opp => c2383 opp u11 u8
  have u17 : ¬ P 55 := fun opp => c2349 opp u12 u7
  have u18 : ¬ P 59 := fun opp => c2333 opp u12 u7
  have u19 : ¬ P 56 := fun opp => c2347 opp u10 u7
  have u20 : ¬ P 60 := fun opp => c2331 opp u10 u7
  have u21 : ¬ P 63 := fun opp => c2607 u5 opp u11 u4
  have u22 : ¬ P 51 := fun opp => c1500 u5 opp u4
  have u23 : ¬ P 71 := fun opp => c1499 u5 opp u3
  have u24 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u25 : ¬ P 69 := fun opp => c2303 opp u24 u12
  have u26 : ¬ P 70 := fun opp => c2298 opp u24 u12
  have u27 : ¬ P 49 := fun opp => c2362 opp arg3 u12
  have u28 : ¬ P 50 := fun opp => c2359 opp arg3 u12
  have u29 : ¬ P 37 := fun opp => c2388 opp arg3 u11
  have u30 : ¬ P 38 := fun opp => c2386 opp arg3 u11
  have u31 : ¬ P 53 := fun opp => c2353 opp arg3 u11
  have u32 : ¬ P 54 := fun opp => c2351 opp arg3 u11
  have u33 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u34 : ¬ P 41 := fun opp => c2380 opp u33 u11
  have u35 : ¬ P 42 := fun opp => c2378 opp u33 u11
  have u36 : ¬ P 45 := fun opp => c2371 opp u33 u11
  have u37 : ¬ P 46 := fun opp => c2368 opp u33 u11
  have u38 : P 21 := Classical.byContradiction fun opp => c41 u33 opp
  have u39 : ¬ P 61 := fun opp => c2328 opp u38 u10
  have u40 : ¬ P 65 := fun opp => c2316 opp u38 u10
  have u41 : ¬ P 57 := fun opp => c2344 opp u24 u10
  have u42 : ¬ P 73 := fun opp => c2290 opp u24 u10
  have u43 : ¬ P 74 := fun opp => c2285 opp u24 u10
  have u44 : ¬ P 66 := fun opp => c2312 opp u38 u10
  have u45 : ¬ P 58 := fun opp => c2337 opp u24 u10
  have u46 : P 23 := Classical.byContradiction fun opp => c42 u38 opp
  have u47 : P 24 := Classical.byContradiction fun opp => c46 u46 opp
  have u48 : ¬ P 43 := fun opp => c1637 arg0 opp u10
  have u49 : ¬ P 48 := fun opp => c2475 arg1 arg0 opp u0
  have u50 : ¬ P 47 := fun opp => c2671 arg0 opp u10 u7
  have u51 : P 84 := Classical.byContradiction fun opp => c3145 arg0 opp arg1 arg2 arg3
  have u52 : ¬ P 64 := fun opp => c2248 u51 opp u1
  have u53 : ¬ P 44 := fun opp => c2249 u51 opp u47
  have u54 : P 52 := Classical.byContradiction fun opp => c61 u13 u15 u29 u30 u14 u16 u34 u35 u48 u53 u36 u37 u50 u49 u27 u28 u22 opp u31 u32
  have u55 : ¬ P 72 := fun opp => c838 opp u54
  have u56 : ¬ P 68 := fun opp => c2305 opp u54 u24
  exact c92 u17 u19 u41 u45 u18 u20 u39 u2 u21 u52 u40 u44 u9 u56 u25 u26 u23 u55 u42 u43

private theorem r3150 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3010 : C3010 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c882 : C882 P)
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
    (c20 : C20 P)
    (c22 : C22 P)
    (c920 : C920 P)
    (c2425 : C2425 P)
    (c650 : C650 P)
    : C3150 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : ¬ P 427 := fun opp => c3010 opp
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u5 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u8 : P 27 := Classical.byContradiction fun opp => c51 u7 opp
  have u9 : ¬ P 432 := fun opp => c882 opp u2 u8
  have u10 : ¬ P 416 := fun opp => c653 opp u7 u8 u0 u1 u2
  have u11 : ¬ P 418 := fun opp => c656 opp u7 u8 u0 u1 u2
  have u12 : ¬ P 420 := fun opp => c659 opp u7 u8 u0 u1 u2
  have u13 : ¬ P 422 := fun opp => c662 opp u7 u8 u0 u1 u2
  have u14 : ¬ P 423 := fun opp => c663 opp u7 u8 u0 u1 u2
  have u15 : ¬ P 424 := fun opp => c665 opp u7 u8 u0 u1 u2
  have u16 : ¬ P 426 := fun opp => c668 opp u7 u8 u0 u1 u2
  have u17 : ¬ P 428 := fun opp => c671 opp u7 u8 u0 u1 u2
  have u18 : ¬ P 430 := fun opp => c674 opp u7 u8 u0 u1 u2
  have u19 : ¬ P 431 := fun opp => c675 opp u7 u8 u0 u1 u2
  have u20 : ¬ P 434 := fun opp => c680 opp u7 u8 u0 u1 u2
  have u21 : ¬ P 415 := fun opp => c651 opp u7 u8 u0 u1 u2
  have u22 : ¬ P 419 := fun opp => c657 opp u7 u8 u0 u1 u2
  have u23 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u24 : P 13 := Classical.byContradiction fun opp => c22 u23 opp
  have u25 : ¬ P 425 := fun opp => c920 opp arg0 u23
  have u26 : ¬ P 421 := fun opp => c2425 opp arg0 u24 arg4
  exact c650 u21 u10 arg1 u11 u22 u12 u26 u13 u14 u15 u25 u16 u3 u17 arg3 u18 u19 u9 arg2 u20

private theorem r3151 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2943 : C2943 P)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3014 : C3014 P)
    (c3001 : C3001 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3037 : C3037 P)
    (c2944 : C2944 P)
    (c3009 : C3009 P)
    (c3140 : C3140 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1500 : C1500 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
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
    (c1865 : C1865 P)
    (c1861 : C1861 P)
    (c1499 : C1499 P)
    (c1078 : C1078 P)
    (c1846 : C1846 P)
    (c1841 : C1841 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c3137 : C3137 P)
    (c50 : C50 P)
    (c1254 : C1254 P)
    (c3136 : C3136 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c1252 : C1252 P)
    (c1132 : C1132 P)
    (c3128 : C3128 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c2167 : C2167 P)
    (c2163 : C2163 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c1817 : C1817 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2153 : C2153 P)
    (c2148 : C2148 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2189 : C2189 P)
    (c2186 : C2186 P)
    (c2178 : C2178 P)
    (c2175 : C2175 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c57 : C57 P)
    (c43 : C43 P)
    (c46 : C46 P)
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
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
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
    (c1156 : C1156 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c1097 : C1097 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c28 : C28 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c1178 : C1178 P)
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
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c494 : C494 P)
    (c482 : C482 P)
    (c488 : C488 P)
    (c476 : C476 P)
    (c473 : C473 P)
    (c467 : C467 P)
    (c485 : C485 P)
    (c479 : C479 P)
    (c470 : C470 P)
    (c1599 : C1599 P)
    (c471 : C471 P)
    (c465 : C465 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1116 : C1116 P)
    (c2478 : C2478 P)
    (c2507 : C2507 P)
    (c3045 : C3045 P)
    (c557 : C557 P)
    (c890 : C890 P)
    (c1089 : C1089 P)
    (c2470 : C2470 P)
    (c2476 : C2476 P)
    (c3144 : C3144 P)
    (c3146 : C3146 P)
    (c3147 : C3147 P)
    (c3148 : C3148 P)
    (c619 : C619 P)
    (c3149 : C3149 P)
    (c371 : C371 P)
    (c768 : C768 P)
    (c1614 : C1614 P)
    (c2412 : C2412 P)
    (c2474 : C2474 P)
    (c2529 : C2529 P)
    (c2662 : C2662 P)
    (c464 : C464 P)
    (c526 : C526 P)
    (c948 : C948 P)
    (c1382 : C1382 P)
    (c3150 : C3150 P)
    (c3142 : C3142 P)
    (c3143 : C3143 P)
    (c3141 : C3141 P)
    (c61 : C61 P)
    (c821 : C821 P)
    (c2171 : C2171 P)
    (c2306 : C2306 P)
    (c2533 : C2533 P)
    (c154 : C154 P)
    (c92 : C92 P)
    (c1833 : C1833 P)
    (c1874 : C1874 P)
    (c2714 : C2714 P)
    (c1850 : C1850 P)
    (c2450 : C2450 P)
    (c278 : C278 P)
    : C3151 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 407 := fun opp => c3014 opp
  have u5 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u6 : ¬ P 311 := fun opp => c3011 opp
  have u7 : ¬ P 307 := fun opp => c3012 opp
  have u8 : ¬ P 62 := fun opp => c3037 opp
  have u9 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u10 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u11 : ¬ P 8 := fun opp => c3140 opp arg1 arg3
  have u12 : ¬ P 7 := fun opp => c15 opp u11
  have u13 : P 273 := Classical.byContradiction fun opp => c3113 arg1 opp arg3
  have u14 : ¬ P 6 := fun opp => c13 opp u11
  have u15 : ¬ P 5 := fun opp => c11 opp u14
  have u16 : ¬ P 4 := fun opp => c8 opp u15
  have u17 : ¬ P 67 := fun opp => c2606 u13 opp u16 u12
  have u18 : ¬ P 2 := fun opp => c3105 opp arg3
  have u19 : ¬ P 1 := fun opp => c3 opp u18
  have u20 : ¬ P 0 := fun opp => c1 opp u19
  have u21 : ¬ P 35 := fun opp => c2393 opp u20 u16
  have u22 : ¬ P 39 := fun opp => c2385 opp u20 u16
  have u23 : ¬ P 175 := fun opp => c1910 opp u16 u11
  have u24 : ¬ P 179 := fun opp => c1892 opp u16 u11
  have u25 : ¬ P 36 := fun opp => c2391 opp u19 u16
  have u26 : ¬ P 40 := fun opp => c2383 opp u19 u16
  have u27 : ¬ P 55 := fun opp => c2349 opp u20 u15
  have u28 : ¬ P 59 := fun opp => c2333 opp u20 u15
  have u29 : ¬ P 56 := fun opp => c2347 opp u18 u15
  have u30 : ¬ P 60 := fun opp => c2331 opp u18 u15
  have u31 : ¬ P 63 := fun opp => c2607 u13 opp u19 u12
  have u32 : ¬ P 51 := fun opp => c1500 u13 opp u12
  have u33 : ¬ P 96 := fun opp => c2198 opp u18 u12
  have u34 : ¬ P 100 := fun opp => c2190 opp u18 u12
  have u35 : ¬ P 95 := fun opp => c2199 opp u19 u12
  have u36 : ¬ P 99 := fun opp => c2191 opp u19 u12
  have u37 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u38 : P 13 := Classical.byContradiction fun opp => c22 u37 opp
  have u39 : P 16 := Classical.byContradiction fun opp => c27 u38 opp
  have u40 : P 17 := Classical.byContradiction fun opp => c35 u39 opp
  have u41 : ¬ P 177 := fun opp => c1904 opp u40 u14
  have u42 : ¬ P 178 := fun opp => c1896 opp u40 u14
  have u43 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u44 : P 21 := Classical.byContradiction fun opp => c41 u43 opp
  have u45 : P 23 := Classical.byContradiction fun opp => c42 u44 opp
  have u46 : P 26 := Classical.byContradiction fun opp => c45 u45 opp
  have u47 : P 27 := Classical.byContradiction fun opp => c51 u46 opp
  have u48 : ¬ P 182 := fun opp => c1882 opp u47 u14
  have u49 : ¬ P 185 := fun opp => c1865 opp u47 u14
  have u50 : ¬ P 186 := fun opp => c1861 opp u47 u14
  have u51 : ¬ P 71 := fun opp => c1499 u13 opp u11
  have u52 : ¬ P 373 := fun opp => c1078 opp u13 u11
  have u53 : ¬ P 189 := fun opp => c1846 opp u47 u11
  have u54 : ¬ P 190 := fun opp => c1841 opp u47 u11
  have u55 : ¬ P 176 := fun opp => c1908 opp u14 u11
  have u56 : ¬ P 180 := fun opp => c1890 opp u14 u11
  have u57 : ¬ P 301 := fun opp => c3137 opp arg1 arg3
  have u58 : P 30 := Classical.byContradiction fun opp => c50 u46 opp
  have u59 : ¬ P 289 := fun opp => c1254 arg1 opp u58
  have u60 : ¬ P 297 := fun opp => c3136 opp u13 u59 u37
  have u61 : ¬ P 249 := fun opp => c1492 u13 opp u3
  have u62 : ¬ P 253 := fun opp => c776 u13 opp
  have u63 : ¬ P 309 := fun opp => c1252 arg1 opp u58
  have u64 : ¬ P 357 := fun opp => c1132 opp arg1 u2
  have u65 : ¬ P 193 := fun opp => c3128 opp arg3
  have u66 : ¬ P 69 := fun opp => c2303 opp u37 u20
  have u67 : ¬ P 70 := fun opp => c2298 opp u37 u20
  have u68 : ¬ P 49 := fun opp => c2362 opp arg3 u20
  have u69 : ¬ P 50 := fun opp => c2359 opp arg3 u20
  have u70 : ¬ P 37 := fun opp => c2388 opp arg3 u19
  have u71 : ¬ P 38 := fun opp => c2386 opp arg3 u19
  have u72 : ¬ P 53 := fun opp => c2353 opp arg3 u19
  have u73 : ¬ P 54 := fun opp => c2351 opp arg3 u19
  have u74 : ¬ P 109 := fun opp => c2167 opp u38 u19
  have u75 : ¬ P 110 := fun opp => c2163 opp u38 u19
  have u76 : ¬ P 41 := fun opp => c2380 opp u43 u19
  have u77 : ¬ P 42 := fun opp => c2378 opp u43 u19
  have u78 : ¬ P 45 := fun opp => c2371 opp u43 u19
  have u79 : ¬ P 46 := fun opp => c2368 opp u43 u19
  have u80 : ¬ P 194 := fun opp => c1817 opp u43 u19
  have u81 : ¬ P 61 := fun opp => c2328 opp u44 u18
  have u82 : ¬ P 65 := fun opp => c2316 opp u44 u18
  have u83 : ¬ P 97 := fun opp => c2197 opp u38 u18
  have u84 : ¬ P 98 := fun opp => c2193 opp u38 u18
  have u85 : ¬ P 113 := fun opp => c2153 opp u38 u18
  have u86 : ¬ P 114 := fun opp => c2148 opp u38 u18
  have u87 : ¬ P 57 := fun opp => c2344 opp u37 u18
  have u88 : ¬ P 73 := fun opp => c2290 opp u37 u18
  have u89 : ¬ P 74 := fun opp => c2285 opp u37 u18
  have u90 : ¬ P 101 := fun opp => c2189 opp u45 u18
  have u91 : ¬ P 102 := fun opp => c2186 opp u45 u18
  have u92 : ¬ P 105 := fun opp => c2178 opp u45 u18
  have u93 : ¬ P 106 := fun opp => c2175 opp u45 u18
  have u94 : ¬ P 66 := fun opp => c2312 opp u44 u18
  have u95 : ¬ P 58 := fun opp => c2337 opp u37 u18
  have u96 : P 31 := Classical.byContradiction fun opp => c57 u58 opp
  have u97 : P 22 := Classical.byContradiction fun opp => c43 u44 opp
  have u98 : P 24 := Classical.byContradiction fun opp => c46 u45 opp
  have u99 : ¬ P 358 := fun opp => c563 opp u43 u97 u98 u47 u96
  have u100 : ¬ P 374 := fun opp => c587 opp u43 u97 u98 u47 u96
  have u101 : ¬ P 372 := fun opp => c584 opp u43 u97 u98 u47 u96
  have u102 : ¬ P 370 := fun opp => c581 opp u43 u97 u98 u47 u96
  have u103 : ¬ P 368 := fun opp => c578 opp u43 u97 u98 u47 u96
  have u104 : ¬ P 366 := fun opp => c575 opp u43 u97 u98 u47 u96
  have u105 : ¬ P 364 := fun opp => c572 opp u43 u97 u98 u47 u96
  have u106 : ¬ P 362 := fun opp => c569 opp u43 u97 u98 u47 u96
  have u107 : ¬ P 360 := fun opp => c566 opp u43 u97 u98 u47 u96
  have u108 : ¬ P 356 := fun opp => c560 opp u43 u97 u98 u47 u96
  have u109 : ¬ P 363 := fun opp => c1112 opp u47 u97
  have u110 : ¬ P 371 := fun opp => c1086 opp u47 u97
  have u111 : ¬ P 346 := fun opp => c544 opp u43 u44 u45 u46 u58
  have u112 : ¬ P 342 := fun opp => c538 opp u43 u44 u45 u46 u58
  have u113 : ¬ P 354 := fun opp => c556 opp u43 u44 u45 u46 u58
  have u114 : ¬ P 348 := fun opp => c547 opp u43 u44 u45 u46 u58
  have u115 : ¬ P 344 := fun opp => c541 opp u43 u44 u45 u46 u58
  have u116 : ¬ P 340 := fun opp => c535 opp u43 u44 u45 u46 u58
  have u117 : ¬ P 338 := fun opp => c532 opp u43 u44 u45 u46 u58
  have u118 : ¬ P 336 := fun opp => c529 opp u43 u44 u45 u46 u58
  have u119 : ¬ P 350 := fun opp => c550 opp u43 u44 u45 u46 u58
  have u120 : ¬ P 250 := fun opp => c395 opp arg3 u37 u38 u39 u58
  have u121 : ¬ P 246 := fun opp => c389 opp arg3 u37 u38 u39 u58
  have u122 : ¬ P 242 := fun opp => c383 opp arg3 u37 u38 u39 u58
  have u123 : ¬ P 254 := fun opp => c401 opp arg3 u37 u38 u39 u58
  have u124 : ¬ P 238 := fun opp => c377 opp arg3 u37 u38 u39 u58
  have u125 : ¬ P 248 := fun opp => c392 opp arg3 u37 u38 u39 u58
  have u126 : ¬ P 244 := fun opp => c386 opp arg3 u37 u38 u39 u58
  have u127 : ¬ P 240 := fun opp => c380 opp arg3 u37 u38 u39 u58
  have u128 : ¬ P 236 := fun opp => c374 opp arg3 u37 u38 u39 u58
  have u129 : ¬ P 252 := fun opp => c1581 opp u58 u37
  have u130 : ¬ P 352 := fun opp => c1156 opp u58 u44
  have u131 : ¬ P 403 := fun opp => c997 opp u10 u98
  have u132 : ¬ P 411 := fun opp => c976 opp u10 u98
  have u133 : ¬ P 412 := fun opp => c975 opp u1 u98
  have u134 : ¬ P 367 := fun opp => c1097 opp u47 u98
  have u135 : ¬ P 343 := fun opp => c1197 opp u46 u44
  have u136 : ¬ P 351 := fun opp => c1158 opp u46 u44
  have u137 : P 14 := Classical.byContradiction fun opp => c28 u38 opp
  have u138 : ¬ P 303 := fun opp => c1390 opp u3 u137
  have u139 : ¬ P 312 := fun opp => c1352 opp u1 u137
  have u140 : ¬ P 243 := fun opp => c1619 opp u39 u37
  have u141 : ¬ P 251 := fun opp => c1583 opp u39 u37
  have u142 : ¬ P 355 := fun opp => c1139 opp u98 u97
  have u143 : ¬ P 359 := fun opp => c1128 opp u98 u97
  have u144 : ¬ P 347 := fun opp => c1178 opp u46 u45
  have u145 : ¬ P 399 := fun opp => c626 opp u45 u98 u0 u10 u1
  have u146 : ¬ P 395 := fun opp => c620 opp u45 u98 u0 u10 u1
  have u147 : ¬ P 410 := fun opp => c643 opp u45 u98 u0 u10 u1
  have u148 : ¬ P 408 := fun opp => c640 opp u45 u98 u0 u10 u1
  have u149 : ¬ P 406 := fun opp => c637 opp u45 u98 u0 u10 u1
  have u150 : ¬ P 404 := fun opp => c634 opp u45 u98 u0 u10 u1
  have u151 : ¬ P 402 := fun opp => c631 opp u45 u98 u0 u10 u1
  have u152 : ¬ P 400 := fun opp => c628 opp u45 u98 u0 u10 u1
  have u153 : ¬ P 398 := fun opp => c625 opp u45 u98 u0 u10 u1
  have u154 : ¬ P 396 := fun opp => c622 opp u45 u98 u0 u10 u1
  have u155 : ¬ P 414 := fun opp => c649 opp u45 u98 u0 u10 u1
  have u156 : ¬ P 335 := fun opp => c1222 opp u45 u44
  have u157 : ¬ P 339 := fun opp => c1211 opp u45 u44
  have u158 : ¬ P 314 := fun opp => c494 opp u38 u137 u2 u3 u1
  have u159 : ¬ P 306 := fun opp => c482 opp u38 u137 u2 u3 u1
  have u160 : ¬ P 310 := fun opp => c488 opp u38 u137 u2 u3 u1
  have u161 : ¬ P 302 := fun opp => c476 opp u38 u137 u2 u3 u1
  have u162 : ¬ P 300 := fun opp => c473 opp u38 u137 u2 u3 u1
  have u163 : ¬ P 296 := fun opp => c467 opp u38 u137 u2 u3 u1
  have u164 : ¬ P 308 := fun opp => c485 opp u38 u137 u2 u3 u1
  have u165 : ¬ P 304 := fun opp => c479 opp u38 u137 u2 u3 u1
  have u166 : ¬ P 298 := fun opp => c470 opp u38 u137 u2 u3 u1
  have u167 : ¬ P 247 := fun opp => c1599 opp u39 u38
  have u168 : ¬ P 299 := fun opp => c471 opp u38 u137 u2 u3 u1
  have u169 : ¬ P 295 := fun opp => c465 opp u38 u137 u2 u3 u1
  have u170 : ¬ P 235 := fun opp => c1668 opp u38 u37
  have u171 : ¬ P 239 := fun opp => c1642 opp u38 u37
  have u172 : ¬ P 361 := fun opp => c1116 opp arg1 arg0
  have u173 : ¬ P 365 := fun opp => c2478 opp arg1 u58 arg0
  have u174 : ¬ P 349 := fun opp => c2507 opp u13 arg0 u11
  have u175 : ¬ P 405 := fun opp => c3045 opp u52 u172 u64 u43 u44
  have u176 : P 369 := Classical.byContradiction fun opp => c557 u142 u108 u64 u99 u143 u107 u172 u106 u109 u105 u173 u104 u134 u103 opp u102 u110 u101 u52 u100
  have u177 : ¬ P 429 := fun opp => c890 opp u176 u98
  have u178 : ¬ P 353 := fun opp => c1089 u176 opp u10
  have u179 : ¬ P 345 := fun opp => c2470 u176 opp u10 u46
  have u180 : ¬ P 111 := fun opp => c2476 u176 opp u58 arg0
  have u181 : ¬ P 237 := fun opp => c3144 opp u179 u178 u174 u43
  have u182 : ¬ P 401 := fun opp => c3146 opp arg0 arg1 arg2 arg3
  have u183 : ¬ P 409 := fun opp => c3147 opp arg0 arg1 arg3
  have u184 : ¬ P 413 := fun opp => c3148 opp arg0 arg1 arg3
  have u185 : P 397 := Classical.byContradiction fun opp => c619 u146 u154 opp u153 u145 u152 u182 u151 u131 u150 u175 u149 u4 u148 u183 u147 u132 u133 u184 u155
  have u186 : ¬ P 241 := fun opp => c3149 opp u176 arg1 arg3
  have u187 : P 245 := Classical.byContradiction fun opp => c371 u170 u128 u181 u124 u171 u127 u186 u122 u140 u126 opp u121 u167 u125 u61 u120 u141 u129 u62 u123
  have u188 : ¬ P 313 := fun opp => c768 opp u187
  have u189 : ¬ P 47 := fun opp => c1614 u187 opp u15
  have u190 : ¬ P 433 := fun opp => c2412 opp u187 u37 u18
  have u191 : ¬ P 192 := fun opp => c2474 u176 u187 opp u5
  have u192 : ¬ P 341 := fun opp => c2529 opp u187 u37 u18
  have u193 : ¬ P 43 := fun opp => c2662 u187 opp u20 u15
  have u194 : P 305 := Classical.byContradiction fun opp => c464 u169 u163 u60 u166 u168 u162 u57 u161 u138 u165 opp u159 u7 u164 u63 u160 u6 u139 u188 u158
  have u195 : P 337 := Classical.byContradiction fun opp => c526 u156 u118 opp u117 u157 u116 u192 u112 u135 u115 u179 u111 u144 u114 u174 u119 u136 u130 u178 u113
  have u196 : ¬ P 417 := fun opp => c948 opp u194 u13
  have u197 : ¬ P 107 := fun opp => c1382 u194 opp u11
  have u198 : ¬ P 84 := fun opp => c3150 opp u196 u190 u177 arg3
  have u199 : ¬ P 52 := fun opp => c3142 opp u198 arg1 arg3
  have u200 : ¬ P 72 := fun opp => c3143 opp u198 arg1 arg3
  have u201 : ¬ P 44 := fun opp => c3141 opp u200 arg1 arg3
  have u202 : P 48 := Classical.byContradiction fun opp => c61 u21 u25 u70 u71 u22 u26 u76 u77 u193 u201 u78 u79 u189 opp u68 u69 u32 u199 u72 u73
  have u203 : ¬ P 112 := fun opp => c821 opp u202
  have u204 : ¬ P 108 := fun opp => c2171 opp u202 u38
  have u205 : ¬ P 68 := fun opp => c2306 opp u202 u46
  have u206 : ¬ P 104 := fun opp => c2533 u195 opp u202 arg3
  have u207 : P 103 := Classical.byContradiction fun opp => c154 u35 u33 u83 u84 u36 u34 u90 u91 opp u206 u92 u93 u197 u204 u74 u75 u180 u203 u85 u86
  have u208 : P 64 := Classical.byContradiction fun opp => c92 u27 u29 u87 u95 u28 u30 u81 u8 u31 opp u82 u94 u17 u205 u66 u67 u51 u200 u88 u89
  have u209 : ¬ P 191 := fun opp => c1833 opp u207 u15
  have u210 : ¬ P 183 := fun opp => c1874 opp u207 u9
  have u211 : ¬ P 187 := fun opp => c2714 opp u207 u9 u16
  have u212 : ¬ P 188 := fun opp => c1850 opp u208 u10
  have u213 : ¬ P 184 := fun opp => c2450 u185 opp u208 u97
  exact c278 u23 u55 u41 u42 u24 u56 arg2 u48 u210 u213 u49 u50 u211 u212 u53 u54 u209 u191 u65 u80

private theorem r3152 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c20 : C20 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c22 : C22 P)
    (c2167 : C2167 P)
    (c2163 : C2163 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2153 : C2153 P)
    (c2148 : C2148 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c42 : C42 P)
    (c2189 : C2189 P)
    (c2186 : C2186 P)
    (c2178 : C2178 P)
    (c2175 : C2175 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c45 : C45 P)
    (c821 : C821 P)
    (c2171 : C2171 P)
    (c2306 : C2306 P)
    (c154 : C154 P)
    (c92 : C92 P)
    (c2181 : C2181 P)
    : C3152 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg16 opp
  have u2 : ¬ P 2 := fun opp => c3105 opp arg16
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : ¬ P 0 := fun opp => c1 opp u3
  have u5 : ¬ P 69 := fun opp => c2303 opp u1 u4
  have u6 : ¬ P 70 := fun opp => c2298 opp u1 u4
  have u7 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u8 : ¬ P 109 := fun opp => c2167 opp u7 u3
  have u9 : ¬ P 110 := fun opp => c2163 opp u7 u3
  have u10 : P 20 := Classical.byContradiction fun opp => c19 arg16 opp
  have u11 : P 21 := Classical.byContradiction fun opp => c41 u10 opp
  have u12 : ¬ P 61 := fun opp => c2328 opp u11 u2
  have u13 : ¬ P 65 := fun opp => c2316 opp u11 u2
  have u14 : ¬ P 97 := fun opp => c2197 opp u7 u2
  have u15 : ¬ P 98 := fun opp => c2193 opp u7 u2
  have u16 : ¬ P 113 := fun opp => c2153 opp u7 u2
  have u17 : ¬ P 114 := fun opp => c2148 opp u7 u2
  have u18 : ¬ P 57 := fun opp => c2344 opp u1 u2
  have u19 : ¬ P 73 := fun opp => c2290 opp u1 u2
  have u20 : ¬ P 74 := fun opp => c2285 opp u1 u2
  have u21 : P 23 := Classical.byContradiction fun opp => c42 u11 opp
  have u22 : ¬ P 101 := fun opp => c2189 opp u21 u2
  have u23 : ¬ P 102 := fun opp => c2186 opp u21 u2
  have u24 : ¬ P 105 := fun opp => c2178 opp u21 u2
  have u25 : ¬ P 106 := fun opp => c2175 opp u21 u2
  have u26 : ¬ P 66 := fun opp => c2312 opp u11 u2
  have u27 : ¬ P 58 := fun opp => c2337 opp u1 u2
  have u28 : P 26 := Classical.byContradiction fun opp => c45 u21 opp
  have u29 : ¬ P 112 := fun opp => c821 opp arg0
  have u30 : ¬ P 108 := fun opp => c2171 opp arg0 u7
  have u31 : ¬ P 68 := fun opp => c2306 opp arg0 u28
  have u32 : P 104 := Classical.byContradiction fun opp => c154 arg13 arg11 u14 u15 arg14 arg12 u22 u23 arg2 opp u24 u25 arg3 u30 u8 u9 arg4 u29 u16 u17
  have u33 : P 64 := Classical.byContradiction fun opp => c92 arg6 arg8 u18 u27 arg7 arg9 u12 u0 arg10 opp u13 u26 arg5 u31 u5 u6 arg15 arg1 u19 u20
  exact c2181 u32 u33 arg16

private theorem r3153 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3009 : C3009 P)
    (c3149 : C3149 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c2470 : C2470 P)
    (c1089 : C1089 P)
    (c3140 : C3140 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c2516 : C2516 P)
    (c2662 : C2662 P)
    (c3144 : C3144 P)
    (c371 : C371 P)
    : C3153 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : ¬ P 241 := fun opp => c3149 opp arg1 arg2 arg3
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : ¬ P 345 := fun opp => c2470 arg1 opp u1 u6
  have u8 : ¬ P 353 := fun opp => c1089 arg1 opp u1
  have u9 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u10 : ¬ P 6 := fun opp => c13 opp u9
  have u11 : ¬ P 5 := fun opp => c11 opp u10
  have u12 : ¬ P 7 := fun opp => c15 opp u9
  have u13 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u14 : ¬ P 249 := fun opp => c1492 u13 opp u0
  have u15 : ¬ P 253 := fun opp => c776 u13 opp
  have u16 : ¬ P 2 := fun opp => c3105 opp arg3
  have u17 : ¬ P 1 := fun opp => c3 opp u16
  have u18 : ¬ P 0 := fun opp => c1 opp u17
  have u19 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u20 : P 13 := Classical.byContradiction fun opp => c22 u19 opp
  have u21 : P 16 := Classical.byContradiction fun opp => c27 u20 opp
  have u22 : P 30 := Classical.byContradiction fun opp => c50 u6 opp
  have u23 : ¬ P 250 := fun opp => c395 opp arg3 u19 u20 u21 u22
  have u24 : ¬ P 246 := fun opp => c389 opp arg3 u19 u20 u21 u22
  have u25 : ¬ P 242 := fun opp => c383 opp arg3 u19 u20 u21 u22
  have u26 : ¬ P 254 := fun opp => c401 opp arg3 u19 u20 u21 u22
  have u27 : ¬ P 238 := fun opp => c377 opp arg3 u19 u20 u21 u22
  have u28 : ¬ P 248 := fun opp => c392 opp arg3 u19 u20 u21 u22
  have u29 : ¬ P 244 := fun opp => c386 opp arg3 u19 u20 u21 u22
  have u30 : ¬ P 240 := fun opp => c380 opp arg3 u19 u20 u21 u22
  have u31 : ¬ P 236 := fun opp => c374 opp arg3 u19 u20 u21 u22
  have u32 : ¬ P 252 := fun opp => c1581 opp u22 u19
  have u33 : ¬ P 243 := fun opp => c1619 opp u21 u19
  have u34 : ¬ P 251 := fun opp => c1583 opp u21 u19
  have u35 : ¬ P 247 := fun opp => c1599 opp u21 u20
  have u36 : ¬ P 235 := fun opp => c1668 opp u20 u19
  have u37 : ¬ P 239 := fun opp => c1642 opp u20 u19
  have u38 : ¬ P 349 := fun opp => c2516 opp arg0 u17 u12
  have u39 : ¬ P 245 := fun opp => c2662 opp arg0 u18 u11
  have u40 : ¬ P 237 := fun opp => c3144 opp u7 u8 u38 u3
  exact c371 u36 u31 u40 u27 u37 u30 u2 u25 u33 u29 u39 u24 u35 u28 u14 u23 u34 u32 u15 u26

private theorem r3154 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3009 : C3009 P)
    (c3149 : C3149 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c2470 : C2470 P)
    (c1089 : C1089 P)
    (c3140 : C3140 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c1614 : C1614 P)
    (c2515 : C2515 P)
    (c371 : C371 P)
    (c3144 : C3144 P)
    : C3154 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : ¬ P 241 := fun opp => c3149 opp arg1 arg2 arg3
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : ¬ P 345 := fun opp => c2470 arg1 opp u1 u6
  have u8 : ¬ P 353 := fun opp => c1089 arg1 opp u1
  have u9 : ¬ P 8 := fun opp => c3140 opp arg2 arg3
  have u10 : ¬ P 6 := fun opp => c13 opp u9
  have u11 : ¬ P 5 := fun opp => c11 opp u10
  have u12 : ¬ P 4 := fun opp => c8 opp u11
  have u13 : ¬ P 7 := fun opp => c15 opp u9
  have u14 : P 273 := Classical.byContradiction fun opp => c3113 arg2 opp arg3
  have u15 : ¬ P 249 := fun opp => c1492 u14 opp u0
  have u16 : ¬ P 253 := fun opp => c776 u14 opp
  have u17 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u18 : P 13 := Classical.byContradiction fun opp => c22 u17 opp
  have u19 : P 16 := Classical.byContradiction fun opp => c27 u18 opp
  have u20 : P 30 := Classical.byContradiction fun opp => c50 u6 opp
  have u21 : ¬ P 250 := fun opp => c395 opp arg3 u17 u18 u19 u20
  have u22 : ¬ P 246 := fun opp => c389 opp arg3 u17 u18 u19 u20
  have u23 : ¬ P 242 := fun opp => c383 opp arg3 u17 u18 u19 u20
  have u24 : ¬ P 254 := fun opp => c401 opp arg3 u17 u18 u19 u20
  have u25 : ¬ P 238 := fun opp => c377 opp arg3 u17 u18 u19 u20
  have u26 : ¬ P 248 := fun opp => c392 opp arg3 u17 u18 u19 u20
  have u27 : ¬ P 244 := fun opp => c386 opp arg3 u17 u18 u19 u20
  have u28 : ¬ P 240 := fun opp => c380 opp arg3 u17 u18 u19 u20
  have u29 : ¬ P 236 := fun opp => c374 opp arg3 u17 u18 u19 u20
  have u30 : ¬ P 252 := fun opp => c1581 opp u20 u17
  have u31 : ¬ P 243 := fun opp => c1619 opp u19 u17
  have u32 : ¬ P 251 := fun opp => c1583 opp u19 u17
  have u33 : ¬ P 247 := fun opp => c1599 opp u19 u18
  have u34 : ¬ P 235 := fun opp => c1668 opp u18 u17
  have u35 : ¬ P 239 := fun opp => c1642 opp u18 u17
  have u36 : ¬ P 245 := fun opp => c1614 opp arg0 u11
  have u37 : ¬ P 349 := fun opp => c2515 opp arg0 u12 u13
  have u38 : P 237 := Classical.byContradiction fun opp => c371 u34 u29 opp u25 u35 u28 u2 u23 u31 u27 u36 u22 u33 u26 u15 u21 u32 u30 u16 u24
  exact c3144 u38 u7 u8 u37 u3

private theorem r3155 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3140 : C3140 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c1499 : C1499 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c2167 : C2167 P)
    (c2163 : C2163 P)
    (c2197 : C2197 P)
    (c2193 : C2193 P)
    (c2153 : C2153 P)
    (c2148 : C2148 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c2189 : C2189 P)
    (c2186 : C2186 P)
    (c2178 : C2178 P)
    (c2175 : C2175 P)
    (c821 : C821 P)
    (c2171 : C2171 P)
    (c3152 : C3152 P)
    (c154 : C154 P)
    (c3143 : C3143 P)
    (c2771 : C2771 P)
    : C3155 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : ¬ P 8 := fun opp => c3140 opp arg4 arg5
  have u2 : ¬ P 7 := fun opp => c15 opp u1
  have u3 : P 273 := Classical.byContradiction fun opp => c3113 arg4 opp arg5
  have u4 : ¬ P 6 := fun opp => c13 opp u1
  have u5 : ¬ P 5 := fun opp => c11 opp u4
  have u6 : ¬ P 4 := fun opp => c8 opp u5
  have u7 : ¬ P 67 := fun opp => c2606 u3 opp u6 u2
  have u8 : ¬ P 2 := fun opp => c3105 opp arg5
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 55 := fun opp => c2349 opp u10 u5
  have u12 : ¬ P 59 := fun opp => c2333 opp u10 u5
  have u13 : ¬ P 56 := fun opp => c2347 opp u8 u5
  have u14 : ¬ P 60 := fun opp => c2331 opp u8 u5
  have u15 : ¬ P 63 := fun opp => c2607 u3 opp u9 u2
  have u16 : ¬ P 96 := fun opp => c2198 opp u8 u2
  have u17 : ¬ P 100 := fun opp => c2190 opp u8 u2
  have u18 : ¬ P 95 := fun opp => c2199 opp u9 u2
  have u19 : ¬ P 99 := fun opp => c2191 opp u9 u2
  have u20 : ¬ P 71 := fun opp => c1499 u3 opp u1
  have u21 : P 11 := Classical.byContradiction fun opp => c20 arg5 opp
  have u22 : P 13 := Classical.byContradiction fun opp => c22 u21 opp
  have u23 : ¬ P 109 := fun opp => c2167 opp u22 u9
  have u24 : ¬ P 110 := fun opp => c2163 opp u22 u9
  have u25 : ¬ P 97 := fun opp => c2197 opp u22 u8
  have u26 : ¬ P 98 := fun opp => c2193 opp u22 u8
  have u27 : ¬ P 113 := fun opp => c2153 opp u22 u8
  have u28 : ¬ P 114 := fun opp => c2148 opp u22 u8
  have u29 : P 20 := Classical.byContradiction fun opp => c19 arg5 opp
  have u30 : P 21 := Classical.byContradiction fun opp => c41 u29 opp
  have u31 : P 23 := Classical.byContradiction fun opp => c42 u30 opp
  have u32 : ¬ P 101 := fun opp => c2189 opp u31 u8
  have u33 : ¬ P 102 := fun opp => c2186 opp u31 u8
  have u34 : ¬ P 105 := fun opp => c2178 opp u31 u8
  have u35 : ¬ P 106 := fun opp => c2175 opp u31 u8
  have u36 : ¬ P 112 := fun opp => c821 opp arg0
  have u37 : ¬ P 108 := fun opp => c2171 opp arg0 u22
  have u38 : P 72 := Classical.byContradiction fun opp => c3152 arg0 opp arg1 arg2 arg3 u7 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 arg5
  have u39 : P 104 := Classical.byContradiction fun opp => c154 u18 u16 u25 u26 u19 u17 u32 u33 arg1 opp u34 u35 arg2 u37 u23 u24 arg3 u36 u27 u28
  have u40 : P 84 := Classical.byContradiction fun opp => c3143 u38 opp arg4 arg5
  exact c2771 u39 u40 u0 arg5

private theorem r3156 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c3000 : C3000 P)
    (c3140 : C3140 P)
    (c15 : C15 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2606 : C2606 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2607 : C2607 P)
    (c1499 : C1499 P)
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
    (c3142 : C3142 P)
    (c92 : C92 P)
    (c2248 : C2248 P)
    : C3156 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u2 : ¬ P 8 := fun opp => c3140 opp arg1 arg2
  have u3 : ¬ P 7 := fun opp => c15 opp u2
  have u4 : P 273 := Classical.byContradiction fun opp => c3113 arg1 opp arg2
  have u5 : ¬ P 6 := fun opp => c13 opp u2
  have u6 : ¬ P 5 := fun opp => c11 opp u5
  have u7 : ¬ P 4 := fun opp => c8 opp u6
  have u8 : ¬ P 67 := fun opp => c2606 u4 opp u7 u3
  have u9 : ¬ P 2 := fun opp => c3105 opp arg2
  have u10 : ¬ P 1 := fun opp => c3 opp u9
  have u11 : ¬ P 0 := fun opp => c1 opp u10
  have u12 : ¬ P 55 := fun opp => c2349 opp u11 u6
  have u13 : ¬ P 59 := fun opp => c2333 opp u11 u6
  have u14 : ¬ P 56 := fun opp => c2347 opp u9 u6
  have u15 : ¬ P 60 := fun opp => c2331 opp u9 u6
  have u16 : ¬ P 63 := fun opp => c2607 u4 opp u10 u3
  have u17 : ¬ P 71 := fun opp => c1499 u4 opp u2
  have u18 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u19 : ¬ P 69 := fun opp => c2303 opp u18 u11
  have u20 : ¬ P 70 := fun opp => c2298 opp u18 u11
  have u21 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u22 : P 21 := Classical.byContradiction fun opp => c41 u21 opp
  have u23 : ¬ P 61 := fun opp => c2328 opp u22 u9
  have u24 : ¬ P 65 := fun opp => c2316 opp u22 u9
  have u25 : ¬ P 57 := fun opp => c2344 opp u18 u9
  have u26 : ¬ P 73 := fun opp => c2290 opp u18 u9
  have u27 : ¬ P 74 := fun opp => c2285 opp u18 u9
  have u28 : ¬ P 66 := fun opp => c2312 opp u22 u9
  have u29 : ¬ P 58 := fun opp => c2337 opp u18 u9
  have u30 : ¬ P 72 := fun opp => c838 opp arg0
  have u31 : ¬ P 68 := fun opp => c2305 opp arg0 u18
  have u32 : P 84 := Classical.byContradiction fun opp => c3142 arg0 opp arg1 arg2
  have u33 : P 64 := Classical.byContradiction fun opp => c92 u12 u14 u25 u29 u13 u15 u23 u0 u16 opp u24 u28 u8 u31 u19 u20 u17 u30 u26 u27
  exact c2248 u32 u33 u1

private theorem r3157 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c2249 : C2249 P)
    (c3141 : C3141 P)
    (c3143 : C3143 P)
    : C3157 P := by
  intro arg0 arg1 arg2
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : P 24 := Classical.byContradiction fun opp => c46 u2 opp
  have u4 : ¬ P 84 := fun opp => c2249 opp arg0 u3
  have u5 : P 72 := Classical.byContradiction fun opp => c3141 arg0 opp arg1 arg2
  exact c3143 u5 u4 arg1 arg2

private theorem r3158 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3003 : C3003 P)
    (c3140 : C3140 P)
    (c3113 : C3113 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2604 : C2604 P)
    (c20 : C20 P)
    (c23 : C23 P)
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
    (c2605 : C2605 P)
    (c1497 : C1497 P)
    (c1078 : C1078 P)
    (c15 : C15 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c1132 : C1132 P)
    (c3106 : C3106 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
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
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c1097 : C1097 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1637 : C1637 P)
    (c2516 : C2516 P)
    (c2662 : C2662 P)
    (c2839 : C2839 P)
    (c3153 : C3153 P)
    (c371 : C371 P)
    (c3144 : C3144 P)
    (c1102 : C1102 P)
    (c2524 : C2524 P)
    (c2527 : C2527 P)
    (c557 : C557 P)
    (c123 : C123 P)
    (c1124 : C1124 P)
    : C3158 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u3 : ¬ P 8 := fun opp => c3140 opp arg1 arg2
  have u4 : P 273 := Classical.byContradiction fun opp => c3113 arg1 opp arg2
  have u5 : ¬ P 6 := fun opp => c13 opp u3
  have u6 : ¬ P 5 := fun opp => c11 opp u5
  have u7 : ¬ P 4 := fun opp => c8 opp u6
  have u8 : ¬ P 87 := fun opp => c2604 u4 opp u7 u3
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u10 : P 12 := Classical.byContradiction fun opp => c23 u9 opp
  have u11 : ¬ P 3 := fun opp => c6 opp u5
  have u12 : ¬ P 77 := fun opp => c2276 opp u10 u11
  have u13 : ¬ P 78 := fun opp => c2269 opp u10 u11
  have u14 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u15 : P 21 := Classical.byContradiction fun opp => c41 u14 opp
  have u16 : P 22 := Classical.byContradiction fun opp => c43 u15 opp
  have u17 : ¬ P 82 := fun opp => c2256 opp u16 u11
  have u18 : ¬ P 93 := fun opp => c2211 opp u16 u5
  have u19 : ¬ P 2 := fun opp => c3105 opp arg2
  have u20 : ¬ P 1 := fun opp => c3 opp u19
  have u21 : ¬ P 0 := fun opp => c1 opp u20
  have u22 : ¬ P 75 := fun opp => c2281 opp u21 u5
  have u23 : ¬ P 79 := fun opp => c2265 opp u21 u5
  have u24 : ¬ P 76 := fun opp => c2279 opp u11 u5
  have u25 : ¬ P 80 := fun opp => c2263 opp u11 u5
  have u26 : ¬ P 83 := fun opp => c2605 u4 opp u20 u3
  have u27 : ¬ P 91 := fun opp => c1497 u4 opp u3
  have u28 : ¬ P 373 := fun opp => c1078 opp u4 u3
  have u29 : ¬ P 7 := fun opp => c15 opp u3
  have u30 : ¬ P 249 := fun opp => c1492 u4 opp u1
  have u31 : ¬ P 253 := fun opp => c776 u4 opp
  have u32 : ¬ P 357 := fun opp => c1132 opp arg1 u0
  have u33 : ¬ P 81 := fun opp => c3106 opp arg2
  have u34 : ¬ P 85 := fun opp => c2246 opp u10 u21
  have u35 : ¬ P 86 := fun opp => c2242 opp u10 u21
  have u36 : ¬ P 89 := fun opp => c2229 opp u10 u21
  have u37 : ¬ P 90 := fun opp => c2223 opp u10 u21
  have u38 : ¬ P 94 := fun opp => c2206 opp u9 u19
  have u39 : P 23 := Classical.byContradiction fun opp => c42 u15 opp
  have u40 : P 26 := Classical.byContradiction fun opp => c45 u39 opp
  have u41 : P 30 := Classical.byContradiction fun opp => c50 u40 opp
  have u42 : P 31 := Classical.byContradiction fun opp => c57 u41 opp
  have u43 : P 24 := Classical.byContradiction fun opp => c46 u39 opp
  have u44 : P 27 := Classical.byContradiction fun opp => c51 u40 opp
  have u45 : ¬ P 358 := fun opp => c563 opp u14 u16 u43 u44 u42
  have u46 : ¬ P 374 := fun opp => c587 opp u14 u16 u43 u44 u42
  have u47 : ¬ P 372 := fun opp => c584 opp u14 u16 u43 u44 u42
  have u48 : ¬ P 370 := fun opp => c581 opp u14 u16 u43 u44 u42
  have u49 : ¬ P 368 := fun opp => c578 opp u14 u16 u43 u44 u42
  have u50 : ¬ P 366 := fun opp => c575 opp u14 u16 u43 u44 u42
  have u51 : ¬ P 364 := fun opp => c572 opp u14 u16 u43 u44 u42
  have u52 : ¬ P 362 := fun opp => c569 opp u14 u16 u43 u44 u42
  have u53 : ¬ P 360 := fun opp => c566 opp u14 u16 u43 u44 u42
  have u54 : ¬ P 356 := fun opp => c560 opp u14 u16 u43 u44 u42
  have u55 : ¬ P 363 := fun opp => c1112 opp u44 u16
  have u56 : ¬ P 371 := fun opp => c1086 opp u44 u16
  have u57 : P 13 := Classical.byContradiction fun opp => c22 u9 opp
  have u58 : P 16 := Classical.byContradiction fun opp => c27 u57 opp
  have u59 : ¬ P 250 := fun opp => c395 opp arg2 u9 u57 u58 u41
  have u60 : ¬ P 246 := fun opp => c389 opp arg2 u9 u57 u58 u41
  have u61 : ¬ P 242 := fun opp => c383 opp arg2 u9 u57 u58 u41
  have u62 : ¬ P 254 := fun opp => c401 opp arg2 u9 u57 u58 u41
  have u63 : ¬ P 238 := fun opp => c377 opp arg2 u9 u57 u58 u41
  have u64 : ¬ P 248 := fun opp => c392 opp arg2 u9 u57 u58 u41
  have u65 : ¬ P 244 := fun opp => c386 opp arg2 u9 u57 u58 u41
  have u66 : ¬ P 240 := fun opp => c380 opp arg2 u9 u57 u58 u41
  have u67 : ¬ P 236 := fun opp => c374 opp arg2 u9 u57 u58 u41
  have u68 : ¬ P 252 := fun opp => c1581 opp u41 u9
  have u69 : ¬ P 367 := fun opp => c1097 opp u44 u43
  have u70 : ¬ P 243 := fun opp => c1619 opp u58 u9
  have u71 : ¬ P 251 := fun opp => c1583 opp u58 u9
  have u72 : ¬ P 355 := fun opp => c1139 opp u43 u16
  have u73 : ¬ P 359 := fun opp => c1128 opp u43 u16
  have u74 : ¬ P 247 := fun opp => c1599 opp u58 u57
  have u75 : ¬ P 235 := fun opp => c1668 opp u57 u9
  have u76 : ¬ P 239 := fun opp => c1642 opp u57 u9
  have u77 : ¬ P 241 := fun opp => c1637 opp arg0 u19
  have u78 : ¬ P 349 := fun opp => c2516 opp arg0 u20 u29
  have u79 : ¬ P 245 := fun opp => c2662 opp arg0 u21 u6
  have u80 : ¬ P 353 := fun opp => c2839 opp arg0 u41 u20 u29
  have u81 : ¬ P 369 := fun opp => c3153 arg0 opp arg1 arg2
  have u82 : P 237 := Classical.byContradiction fun opp => c371 u75 u67 opp u63 u76 u66 u77 u61 u70 u65 u79 u60 u74 u64 u30 u59 u71 u68 u31 u62
  have u83 : P 345 := Classical.byContradiction fun opp => c3144 u82 opp u80 u78 u14
  have u84 : ¬ P 365 := fun opp => c1102 opp u83 u2
  have u85 : ¬ P 92 := fun opp => c2524 u83 u82 opp arg2
  have u86 : ¬ P 88 := fun opp => c2527 u83 opp u2 arg2
  have u87 : P 361 := Classical.byContradiction fun opp => c557 u72 u54 u32 u45 u73 u53 opp u52 u55 u51 u84 u50 u69 u49 u81 u48 u56 u47 u28 u46
  have u88 : P 84 := Classical.byContradiction fun opp => c123 u22 u24 u12 u13 u23 u25 u33 u17 u26 opp u34 u35 u8 u86 u36 u37 u27 u85 u18 u38
  exact c1124 u87 u88 arg2

private theorem r3159 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3003 : C3003 P)
    (c3106 : C3106 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c19 : C19 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c2206 : C2206 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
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
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c1097 : C1097 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c1132 : C1132 P)
    (c3113 : C3113 P)
    (c776 : C776 P)
    (c1492 : C1492 P)
    (c3140 : C3140 P)
    (c13 : C13 P)
    (c15 : C15 P)
    (c1078 : C1078 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c6 : C6 P)
    (c11 : C11 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c1500 : C1500 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c8 : C8 P)
    (c2383 : C2383 P)
    (c2391 : C2391 P)
    (c2385 : C2385 P)
    (c2393 : C2393 P)
    (c2604 : C2604 P)
    (c3151 : C3151 P)
    (c2543 : C2543 P)
    (c2847 : C2847 P)
    (c2544 : C2544 P)
    (c3155 : C3155 P)
    (c3156 : C3156 P)
    (c3157 : C3157 P)
    (c3158 : C3158 P)
    (c61 : C61 P)
    (c1614 : C1614 P)
    (c2515 : C2515 P)
    (c2671 : C2671 P)
    (c2838 : C2838 P)
    (c3154 : C3154 P)
    (c371 : C371 P)
    (c3144 : C3144 P)
    (c1102 : C1102 P)
    (c2524 : C2524 P)
    (c2527 : C2527 P)
    (c557 : C557 P)
    (c123 : C123 P)
    (c1124 : C1124 P)
    : C3159 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u3 : ¬ P 81 := fun opp => c3106 opp arg2
  have u4 : ¬ P 2 := fun opp => c3105 opp arg2
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 0 := fun opp => c1 opp u5
  have u7 : ¬ P 49 := fun opp => c2362 opp arg2 u6
  have u8 : ¬ P 50 := fun opp => c2359 opp arg2 u6
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u10 : P 12 := Classical.byContradiction fun opp => c23 u9 opp
  have u11 : ¬ P 85 := fun opp => c2246 opp u10 u6
  have u12 : ¬ P 86 := fun opp => c2242 opp u10 u6
  have u13 : ¬ P 89 := fun opp => c2229 opp u10 u6
  have u14 : ¬ P 90 := fun opp => c2223 opp u10 u6
  have u15 : ¬ P 37 := fun opp => c2388 opp arg2 u5
  have u16 : ¬ P 38 := fun opp => c2386 opp arg2 u5
  have u17 : ¬ P 53 := fun opp => c2353 opp arg2 u5
  have u18 : ¬ P 54 := fun opp => c2351 opp arg2 u5
  have u19 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u20 : ¬ P 41 := fun opp => c2380 opp u19 u5
  have u21 : ¬ P 42 := fun opp => c2378 opp u19 u5
  have u22 : ¬ P 45 := fun opp => c2371 opp u19 u5
  have u23 : ¬ P 46 := fun opp => c2368 opp u19 u5
  have u24 : ¬ P 94 := fun opp => c2206 opp u9 u4
  have u25 : P 21 := Classical.byContradiction fun opp => c41 u19 opp
  have u26 : P 23 := Classical.byContradiction fun opp => c42 u25 opp
  have u27 : P 26 := Classical.byContradiction fun opp => c45 u26 opp
  have u28 : P 30 := Classical.byContradiction fun opp => c50 u27 opp
  have u29 : P 31 := Classical.byContradiction fun opp => c57 u28 opp
  have u30 : P 22 := Classical.byContradiction fun opp => c43 u25 opp
  have u31 : P 24 := Classical.byContradiction fun opp => c46 u26 opp
  have u32 : P 27 := Classical.byContradiction fun opp => c51 u27 opp
  have u33 : ¬ P 358 := fun opp => c563 opp u19 u30 u31 u32 u29
  have u34 : ¬ P 374 := fun opp => c587 opp u19 u30 u31 u32 u29
  have u35 : ¬ P 372 := fun opp => c584 opp u19 u30 u31 u32 u29
  have u36 : ¬ P 370 := fun opp => c581 opp u19 u30 u31 u32 u29
  have u37 : ¬ P 368 := fun opp => c578 opp u19 u30 u31 u32 u29
  have u38 : ¬ P 366 := fun opp => c575 opp u19 u30 u31 u32 u29
  have u39 : ¬ P 364 := fun opp => c572 opp u19 u30 u31 u32 u29
  have u40 : ¬ P 362 := fun opp => c569 opp u19 u30 u31 u32 u29
  have u41 : ¬ P 360 := fun opp => c566 opp u19 u30 u31 u32 u29
  have u42 : ¬ P 356 := fun opp => c560 opp u19 u30 u31 u32 u29
  have u43 : ¬ P 363 := fun opp => c1112 opp u32 u30
  have u44 : ¬ P 371 := fun opp => c1086 opp u32 u30
  have u45 : P 13 := Classical.byContradiction fun opp => c22 u9 opp
  have u46 : P 16 := Classical.byContradiction fun opp => c27 u45 opp
  have u47 : ¬ P 250 := fun opp => c395 opp arg2 u9 u45 u46 u28
  have u48 : ¬ P 246 := fun opp => c389 opp arg2 u9 u45 u46 u28
  have u49 : ¬ P 242 := fun opp => c383 opp arg2 u9 u45 u46 u28
  have u50 : ¬ P 254 := fun opp => c401 opp arg2 u9 u45 u46 u28
  have u51 : ¬ P 238 := fun opp => c377 opp arg2 u9 u45 u46 u28
  have u52 : ¬ P 248 := fun opp => c392 opp arg2 u9 u45 u46 u28
  have u53 : ¬ P 244 := fun opp => c386 opp arg2 u9 u45 u46 u28
  have u54 : ¬ P 240 := fun opp => c380 opp arg2 u9 u45 u46 u28
  have u55 : ¬ P 236 := fun opp => c374 opp arg2 u9 u45 u46 u28
  have u56 : ¬ P 252 := fun opp => c1581 opp u28 u9
  have u57 : ¬ P 367 := fun opp => c1097 opp u32 u31
  have u58 : ¬ P 243 := fun opp => c1619 opp u46 u9
  have u59 : ¬ P 251 := fun opp => c1583 opp u46 u9
  have u60 : ¬ P 355 := fun opp => c1139 opp u31 u30
  have u61 : ¬ P 359 := fun opp => c1128 opp u31 u30
  have u62 : ¬ P 247 := fun opp => c1599 opp u46 u45
  have u63 : ¬ P 235 := fun opp => c1668 opp u45 u9
  have u64 : ¬ P 239 := fun opp => c1642 opp u45 u9
  have u65 : ¬ P 357 := fun opp => c1132 opp arg0 u0
  have u66 : P 273 := Classical.byContradiction fun opp => c3113 arg0 opp arg2
  have u67 : ¬ P 253 := fun opp => c776 u66 opp
  have u68 : ¬ P 249 := fun opp => c1492 u66 opp u1
  have u69 : ¬ P 8 := fun opp => c3140 opp arg0 arg2
  have u70 : ¬ P 6 := fun opp => c13 opp u69
  have u71 : ¬ P 7 := fun opp => c15 opp u69
  have u72 : ¬ P 373 := fun opp => c1078 opp u66 u69
  have u73 : ¬ P 91 := fun opp => c1497 u66 opp u69
  have u74 : ¬ P 83 := fun opp => c2605 u66 opp u5 u69
  have u75 : ¬ P 3 := fun opp => c6 opp u70
  have u76 : ¬ P 5 := fun opp => c11 opp u70
  have u77 : ¬ P 80 := fun opp => c2263 opp u75 u70
  have u78 : ¬ P 76 := fun opp => c2279 opp u75 u70
  have u79 : ¬ P 79 := fun opp => c2265 opp u6 u70
  have u80 : ¬ P 75 := fun opp => c2281 opp u6 u70
  have u81 : ¬ P 93 := fun opp => c2211 opp u30 u70
  have u82 : ¬ P 51 := fun opp => c1500 u66 opp u71
  have u83 : ¬ P 82 := fun opp => c2256 opp u30 u75
  have u84 : ¬ P 78 := fun opp => c2269 opp u10 u75
  have u85 : ¬ P 77 := fun opp => c2276 opp u10 u75
  have u86 : ¬ P 4 := fun opp => c8 opp u76
  have u87 : ¬ P 40 := fun opp => c2383 opp u5 u86
  have u88 : ¬ P 36 := fun opp => c2391 opp u5 u86
  have u89 : ¬ P 39 := fun opp => c2385 opp u6 u86
  have u90 : ¬ P 35 := fun opp => c2393 opp u6 u86
  have u91 : ¬ P 87 := fun opp => c2604 u66 opp u86 u69
  have u92 : ¬ P 9 := fun opp => c3151 opp arg0 arg1 arg2
  have u93 : ¬ P 111 := fun opp => c2543 arg0 opp u28 u92
  have u94 : ¬ P 107 := fun opp => c2847 arg0 opp u28 u71 u92
  have u95 : ¬ P 103 := fun opp => c2544 arg0 opp u76 u92
  have u96 : ¬ P 48 := fun opp => c3155 opp u95 u94 u93 arg0 arg2
  have u97 : ¬ P 52 := fun opp => c3156 opp arg0 arg2
  have u98 : ¬ P 44 := fun opp => c3157 opp arg0 arg2
  have u99 : ¬ P 43 := fun opp => c3158 opp arg0 arg2
  have u100 : P 47 := Classical.byContradiction fun opp => c61 u90 u88 u15 u16 u89 u87 u20 u21 u99 u98 u22 u23 opp u96 u7 u8 u82 u97 u17 u18
  have u101 : ¬ P 245 := fun opp => c1614 opp u100 u76
  have u102 : ¬ P 349 := fun opp => c2515 opp u100 u86 u71
  have u103 : ¬ P 241 := fun opp => c2671 opp u100 u4 u76
  have u104 : ¬ P 353 := fun opp => c2838 opp u100 u28 u86 u71
  have u105 : ¬ P 369 := fun opp => c3154 u100 opp arg0 arg2
  have u106 : P 237 := Classical.byContradiction fun opp => c371 u63 u55 opp u51 u64 u54 u103 u49 u58 u53 u101 u48 u62 u52 u68 u47 u59 u56 u67 u50
  have u107 : P 345 := Classical.byContradiction fun opp => c3144 u106 opp u104 u102 u19
  have u108 : ¬ P 365 := fun opp => c1102 opp u107 u2
  have u109 : ¬ P 92 := fun opp => c2524 u107 u106 opp arg2
  have u110 : ¬ P 88 := fun opp => c2527 u107 opp u2 arg2
  have u111 : P 361 := Classical.byContradiction fun opp => c557 u60 u42 u65 u33 u61 u41 opp u40 u43 u39 u108 u38 u57 u37 u105 u36 u44 u35 u72 u34
  have u112 : P 84 := Classical.byContradiction fun opp => c123 u80 u78 u85 u84 u79 u77 u3 u83 u74 opp u11 u12 u91 u110 u13 u14 u73 u109 u81 u24
  exact c1124 u111 u112 arg2

private theorem r3160 (P : Nat → Prop)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c3037 : C3037 P)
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
    (c1492 : C1492 P)
    (c1583 : C1583 P)
    (c1581 : C1581 P)
    (c776 : C776 P)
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
    (c3105 : C3105 P)
    (c2671 : C2671 P)
    (c371 : C371 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c3064 : C3064 P)
    (c2303 : C2303 P)
    (c2298 : C2298 P)
    (c2328 : C2328 P)
    (c2316 : C2316 P)
    (c2344 : C2344 P)
    (c2290 : C2290 P)
    (c2285 : C2285 P)
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c1498 : C1498 P)
    (c2607 : C2607 P)
    (c2606 : C2606 P)
    (c2515 : C2515 P)
    (c2838 : C2838 P)
    (c3144 : C3144 P)
    (c1189 : C1189 P)
    (c2525 : C2525 P)
    (c92 : C92 P)
    : C3160 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 287 := fun opp => c3002 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : ¬ P 307 := fun opp => c3012 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u6 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u7 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u8 : ¬ P 62 := fun opp => c3037 opp
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg5 opp
  have u10 : P 13 := Classical.byContradiction fun opp => c22 u9 opp
  have u11 : P 14 := Classical.byContradiction fun opp => c28 u10 opp
  have u12 : ¬ P 257 := fun opp => c2547 arg4 opp u6 u11
  have u13 : P 16 := Classical.byContradiction fun opp => c27 u10 opp
  have u14 : P 17 := Classical.byContradiction fun opp => c35 u13 opp
  have u15 : P 12 := Classical.byContradiction fun opp => c23 u9 opp
  have u16 : P 20 := Classical.byContradiction fun opp => c19 arg5 opp
  have u17 : P 21 := Classical.byContradiction fun opp => c41 u16 opp
  have u18 : P 23 := Classical.byContradiction fun opp => c42 u17 opp
  have u19 : P 26 := Classical.byContradiction fun opp => c45 u18 opp
  have u20 : P 30 := Classical.byContradiction fun opp => c50 u19 opp
  have u21 : P 31 := Classical.byContradiction fun opp => c57 u20 opp
  have u22 : ¬ P 264 := fun opp => c417 opp arg5 u15 u11 u14 u21
  have u23 : ¬ P 259 := fun opp => c1542 opp u11 u15
  have u24 : ¬ P 271 := fun opp => c1505 opp u14 u15
  have u25 : ¬ P 274 := fun opp => c432 opp arg5 u15 u11 u14 u21
  have u26 : ¬ P 265 := fun opp => c2546 arg4 opp u20 u15
  have u27 : ¬ P 268 := fun opp => c423 opp arg5 u15 u11 u14 u21
  have u28 : ¬ P 267 := fun opp => c1519 opp u14 u11
  have u29 : ¬ P 258 := fun opp => c408 opp arg5 u15 u11 u14 u21
  have u30 : ¬ P 272 := fun opp => c1503 opp u21 u15
  have u31 : ¬ P 262 := fun opp => c414 opp arg5 u15 u11 u14 u21
  have u32 : ¬ P 266 := fun opp => c420 opp arg5 u15 u11 u14 u21
  have u33 : ¬ P 256 := fun opp => c405 opp arg5 u15 u11 u14 u21
  have u34 : ¬ P 255 := fun opp => c1565 opp u11 u15
  have u35 : ¬ P 260 := fun opp => c411 opp arg5 u15 u11 u14 u21
  have u36 : ¬ P 270 := fun opp => c426 opp arg5 u15 u11 u14 u21
  have u37 : ¬ P 261 := fun opp => c1275 arg4 opp u20
  have u38 : ¬ P 263 := fun opp => c1531 opp u14 u15
  have u39 : ¬ P 269 := fun opp => c1274 arg4 opp u20
  have u40 : P 273 := Classical.byContradiction fun opp => c402 u34 u33 u12 u29 u23 u35 u37 u31 u38 u22 u26 u32 u28 u27 u39 u36 u24 u30 opp u25
  have u41 : ¬ P 249 := fun opp => c1492 u40 opp u7
  have u42 : ¬ P 251 := fun opp => c1583 opp u13 u9
  have u43 : ¬ P 252 := fun opp => c1581 opp u20 u9
  have u44 : ¬ P 253 := fun opp => c776 u40 opp
  have u45 : ¬ P 314 := fun opp => c494 opp u10 u11 u5 u7 u6
  have u46 : ¬ P 312 := fun opp => c1352 opp u6 u11
  have u47 : ¬ P 298 := fun opp => c470 opp u10 u11 u5 u7 u6
  have u48 : ¬ P 310 := fun opp => c488 opp u10 u11 u5 u7 u6
  have u49 : ¬ P 289 := fun opp => c1444 opp u40 u7
  have u50 : ¬ P 297 := fun opp => c3136 opp u40 u49 u9
  have u51 : ¬ P 306 := fun opp => c482 opp u10 u11 u5 u7 u6
  have u52 : ¬ P 305 := fun opp => c1271 arg4 opp u20
  have u53 : ¬ P 304 := fun opp => c479 opp u10 u11 u5 u7 u6
  have u54 : ¬ P 308 := fun opp => c485 opp u10 u11 u5 u7 u6
  have u55 : ¬ P 299 := fun opp => c471 opp u10 u11 u5 u7 u6
  have u56 : ¬ P 296 := fun opp => c467 opp u10 u11 u5 u7 u6
  have u57 : ¬ P 295 := fun opp => c465 opp u10 u11 u5 u7 u6
  have u58 : ¬ P 300 := fun opp => c473 opp u10 u11 u5 u7 u6
  have u59 : ¬ P 303 := fun opp => c1390 opp u7 u11
  have u60 : ¬ P 309 := fun opp => c2545 arg4 opp u20 u7
  have u61 : ¬ P 302 := fun opp => c476 opp u10 u11 u5 u7 u6
  have u62 : ¬ P 294 := fun opp => c463 opp u9 u15 u5 u1 u2
  have u63 : ¬ P 288 := fun opp => c454 opp u9 u15 u5 u1 u2
  have u64 : ¬ P 286 := fun opp => c451 opp u9 u15 u5 u1 u2
  have u65 : ¬ P 284 := fun opp => c448 opp u9 u15 u5 u1 u2
  have u66 : ¬ P 293 := fun opp => c1434 opp u40 u7
  have u67 : ¬ P 283 := fun opp => c1458 opp u1 u15
  have u68 : ¬ P 291 := fun opp => c1440 opp u1 u15
  have u69 : ¬ P 292 := fun opp => c1438 opp u2 u15
  have u70 : ¬ P 278 := fun opp => c439 opp u9 u15 u5 u1 u2
  have u71 : ¬ P 281 := fun opp => c765 arg4 opp
  have u72 : ¬ P 282 := fun opp => c445 opp u9 u15 u5 u1 u2
  have u73 : ¬ P 276 := fun opp => c436 opp u9 u15 u5 u1 u2
  have u74 : ¬ P 275 := fun opp => c434 opp u9 u15 u5 u1 u2
  have u75 : ¬ P 280 := fun opp => c442 opp u9 u15 u5 u1 u2
  have u76 : ¬ P 279 := fun opp => c440 opp u9 u15 u5 u1 u2
  have u77 : ¬ P 285 := fun opp => c1273 arg4 opp u20
  have u78 : ¬ P 290 := fun opp => c457 opp u9 u15 u5 u1 u2
  have u79 : P 277 := Classical.byContradiction fun opp => c433 u74 u73 opp u70 u76 u75 u71 u72 u67 u65 u77 u64 u0 u63 u49 u78 u68 u69 u66 u62
  have u80 : ¬ P 301 := fun opp => c2580 opp u79 u20 u9
  have u81 : P 313 := Classical.byContradiction fun opp => c464 u57 u56 u50 u47 u55 u58 u80 u61 u59 u53 u52 u51 u3 u54 u60 u48 u4 u46 opp u45
  have u82 : ¬ P 245 := fun opp => c768 u81 opp
  have u83 : ¬ P 238 := fun opp => c377 opp arg5 u9 u10 u13 u20
  have u84 : ¬ P 248 := fun opp => c392 opp arg5 u9 u10 u13 u20
  have u85 : ¬ P 247 := fun opp => c1599 opp u13 u10
  have u86 : ¬ P 250 := fun opp => c395 opp arg5 u9 u10 u13 u20
  have u87 : ¬ P 239 := fun opp => c1642 opp u10 u9
  have u88 : ¬ P 244 := fun opp => c386 opp arg5 u9 u10 u13 u20
  have u89 : ¬ P 243 := fun opp => c1619 opp u13 u9
  have u90 : ¬ P 236 := fun opp => c374 opp arg5 u9 u10 u13 u20
  have u91 : ¬ P 235 := fun opp => c1668 opp u10 u9
  have u92 : ¬ P 240 := fun opp => c380 opp arg5 u9 u10 u13 u20
  have u93 : ¬ P 254 := fun opp => c401 opp arg5 u9 u10 u13 u20
  have u94 : ¬ P 246 := fun opp => c389 opp arg5 u9 u10 u13 u20
  have u95 : ¬ P 242 := fun opp => c383 opp arg5 u9 u10 u13 u20
  have u96 : ¬ P 2 := fun opp => c3105 opp arg5
  have u97 : ¬ P 241 := fun opp => c2671 opp arg3 u96 arg1
  have u98 : P 237 := Classical.byContradiction fun opp => c371 u91 u90 opp u83 u87 u92 u97 u95 u89 u88 u82 u94 u85 u84 u41 u86 u42 u43 u44 u93
  have u99 : ¬ P 1 := fun opp => c3 opp u96
  have u100 : ¬ P 0 := fun opp => c1 opp u99
  have u101 : ¬ P 55 := fun opp => c2349 opp u100 arg1
  have u102 : ¬ P 59 := fun opp => c2333 opp u100 arg1
  have u103 : ¬ P 56 := fun opp => c2347 opp u96 arg1
  have u104 : ¬ P 60 := fun opp => c2331 opp u96 arg1
  have u105 : ¬ P 4 := fun opp => c3064 u81 opp
  have u106 : ¬ P 69 := fun opp => c2303 opp u9 u100
  have u107 : ¬ P 70 := fun opp => c2298 opp u9 u100
  have u108 : ¬ P 61 := fun opp => c2328 opp u17 u96
  have u109 : ¬ P 65 := fun opp => c2316 opp u17 u96
  have u110 : ¬ P 57 := fun opp => c2344 opp u9 u96
  have u111 : ¬ P 73 := fun opp => c2290 opp u9 u96
  have u112 : ¬ P 74 := fun opp => c2285 opp u9 u96
  have u113 : ¬ P 66 := fun opp => c2312 opp u17 u96
  have u114 : ¬ P 58 := fun opp => c2337 opp u9 u96
  have u115 : ¬ P 71 := fun opp => c1498 u40 opp arg0
  have u116 : ¬ P 63 := fun opp => c2607 u40 opp u99 arg0
  have u117 : ¬ P 67 := fun opp => c2606 u40 opp u105 arg0
  have u118 : ¬ P 349 := fun opp => c2515 opp arg3 u105 arg0
  have u119 : ¬ P 353 := fun opp => c2838 opp arg3 u20 u105 arg0
  have u120 : P 345 := Classical.byContradiction fun opp => c3144 u98 opp u119 u118 u16
  have u121 : ¬ P 68 := fun opp => c1189 u120 opp arg5
  have u122 : ¬ P 72 := fun opp => c2525 u120 u98 opp arg5
  exact c92 u101 u103 u110 u114 u102 u104 u108 u8 u116 arg2 u109 u113 u117 u121 u106 u107 u115 u122 u111 u112

private theorem r3161 (P : Nat → Prop)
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
    (c768 : C768 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c3105 : C3105 P)
    (c544 : C544 P)
    (c538 : C538 P)
    (c556 : C556 P)
    (c547 : C547 P)
    (c541 : C541 P)
    (c535 : C535 P)
    (c532 : C532 P)
    (c529 : C529 P)
    (c550 : C550 P)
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
    (c1156 : C1156 P)
    (c1197 : C1197 P)
    (c1158 : C1158 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1178 : C1178 P)
    (c1222 : C1222 P)
    (c1211 : C1211 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c2671 : C2671 P)
    (c371 : C371 P)
    (c760 : C760 P)
    (c1202 : C1202 P)
    (c3160 : C3160 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c1144 : C1144 P)
    (c1183 : C1183 P)
    (c2506 : C2506 P)
    (c526 : C526 P)
    : C3161 P := by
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
  have u77 : ¬ P 245 := fun opp => c768 u76 opp
  have u78 : ¬ P 249 := fun opp => c1492 u43 opp u5
  have u79 : ¬ P 253 := fun opp => c776 u43 opp
  have u80 : ¬ P 2 := fun opp => c3105 opp arg4
  have u81 : ¬ P 346 := fun opp => c544 opp u19 u20 u21 u22 u23
  have u82 : ¬ P 342 := fun opp => c538 opp u19 u20 u21 u22 u23
  have u83 : ¬ P 354 := fun opp => c556 opp u19 u20 u21 u22 u23
  have u84 : ¬ P 348 := fun opp => c547 opp u19 u20 u21 u22 u23
  have u85 : ¬ P 344 := fun opp => c541 opp u19 u20 u21 u22 u23
  have u86 : ¬ P 340 := fun opp => c535 opp u19 u20 u21 u22 u23
  have u87 : ¬ P 338 := fun opp => c532 opp u19 u20 u21 u22 u23
  have u88 : ¬ P 336 := fun opp => c529 opp u19 u20 u21 u22 u23
  have u89 : ¬ P 350 := fun opp => c550 opp u19 u20 u21 u22 u23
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
  have u100 : ¬ P 352 := fun opp => c1156 opp u23 u20
  have u101 : ¬ P 343 := fun opp => c1197 opp u22 u20
  have u102 : ¬ P 351 := fun opp => c1158 opp u22 u20
  have u103 : ¬ P 243 := fun opp => c1619 opp u16 u8
  have u104 : ¬ P 251 := fun opp => c1583 opp u16 u8
  have u105 : ¬ P 347 := fun opp => c1178 opp u22 u21
  have u106 : ¬ P 335 := fun opp => c1222 opp u21 u20
  have u107 : ¬ P 339 := fun opp => c1211 opp u21 u20
  have u108 : ¬ P 247 := fun opp => c1599 opp u16 u9
  have u109 : ¬ P 235 := fun opp => c1668 opp u9 u8
  have u110 : ¬ P 239 := fun opp => c1642 opp u9 u8
  have u111 : ¬ P 241 := fun opp => c2671 opp arg2 u80 arg0
  have u112 : P 237 := Classical.byContradiction fun opp => c371 u109 u98 opp u94 u110 u97 u111 u92 u103 u96 u77 u91 u108 u95 u78 u90 u104 u99 u79 u93
  have u113 : ¬ P 337 := fun opp => c760 opp u112
  have u114 : ¬ P 341 := fun opp => c1202 opp u112 u19
  have u115 : P 7 := Classical.byContradiction fun opp => c3160 opp arg0 arg1 arg2 arg3 arg4
  have u116 : P 8 := Classical.byContradiction fun opp => c15 u115 opp
  have u117 : P 9 := Classical.byContradiction fun opp => c17 u116 opp
  have u118 : ¬ P 353 := fun opp => c1144 opp u43 u116
  have u119 : ¬ P 345 := fun opp => c1183 opp u76 u117
  have u120 : ¬ P 349 := fun opp => c2506 opp u76 u24 u117
  exact c526 u106 u88 u113 u87 u107 u86 u114 u82 u101 u85 u119 u81 u105 u84 u120 u89 u102 u100 u118 u83

private theorem r3162 (P : Nat → Prop)
    (c10 : C10 P)
    (c11 : C11 P)
    (c15 : C15 P)
    (c3135 : C3135 P)
    (c1906 : C1906 P)
    : C3162 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 7 := Classical.byContradiction fun opp => c10 arg0 opp
  have u1 : P 6 := Classical.byContradiction fun opp => c11 arg0 opp
  have u2 : P 8 := Classical.byContradiction fun opp => c15 u0 opp
  have u3 : P 177 := Classical.byContradiction fun opp => c3135 u1 opp u2 arg2 arg3
  exact c1906 u3 u1 arg1

private theorem r3163 (P : Nat → Prop)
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
    (c17 : C17 P)
    (c1144 : C1144 P)
    (c1183 : C1183 P)
    (c2506 : C2506 P)
    (c526 : C526 P)
    : C3163 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 21 := Classical.byContradiction fun opp => c41 arg5 opp
  have u1 : P 23 := Classical.byContradiction fun opp => c42 u0 opp
  have u2 : P 26 := Classical.byContradiction fun opp => c45 u1 opp
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 346 := fun opp => c544 opp arg5 u0 u1 u2 u3
  have u5 : ¬ P 342 := fun opp => c538 opp arg5 u0 u1 u2 u3
  have u6 : ¬ P 354 := fun opp => c556 opp arg5 u0 u1 u2 u3
  have u7 : ¬ P 348 := fun opp => c547 opp arg5 u0 u1 u2 u3
  have u8 : ¬ P 344 := fun opp => c541 opp arg5 u0 u1 u2 u3
  have u9 : ¬ P 340 := fun opp => c535 opp arg5 u0 u1 u2 u3
  have u10 : ¬ P 338 := fun opp => c532 opp arg5 u0 u1 u2 u3
  have u11 : ¬ P 336 := fun opp => c529 opp arg5 u0 u1 u2 u3
  have u12 : ¬ P 350 := fun opp => c550 opp arg5 u0 u1 u2 u3
  have u13 : ¬ P 352 := fun opp => c1156 opp u3 u0
  have u14 : P 31 := Classical.byContradiction fun opp => c57 u3 opp
  have u15 : ¬ P 343 := fun opp => c1197 opp u2 u0
  have u16 : ¬ P 351 := fun opp => c1158 opp u2 u0
  have u17 : ¬ P 347 := fun opp => c1178 opp u2 u1
  have u18 : ¬ P 335 := fun opp => c1222 opp u1 u0
  have u19 : ¬ P 339 := fun opp => c1211 opp u1 u0
  have u20 : P 9 := Classical.byContradiction fun opp => c17 arg0 opp
  have u21 : ¬ P 353 := fun opp => c1144 opp arg4 arg0
  have u22 : ¬ P 345 := fun opp => c1183 opp arg3 u20
  have u23 : ¬ P 349 := fun opp => c2506 opp arg3 u14 u20
  exact c526 u18 u11 arg1 u10 u19 u9 arg2 u5 u15 u8 u22 u4 u17 u7 u23 u12 u16 u13 u21 u6

private theorem r3164 (P : Nat → Prop)
    (c3002 : C3002 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3012 : C3012 P)
    (c3011 : C3011 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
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
    (c768 : C768 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c3106 : C3106 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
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
    (c2671 : C2671 P)
    (c3161 : C3161 P)
    (c371 : C371 P)
    (c1205 : C1205 P)
    (c2248 : C2248 P)
    (c760 : C760 P)
    (c3163 : C3163 P)
    (c13 : C13 P)
    (c15 : C15 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c2515 : C2515 P)
    (c2838 : C2838 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c3144 : C3144 P)
    (c2524 : C2524 P)
    (c2527 : C2527 P)
    (c123 : C123 P)
    : C3164 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 287 := fun opp => c3002 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : ¬ P 307 := fun opp => c3012 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u6 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u9 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u10 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u11 : P 13 := Classical.byContradiction fun opp => c22 u10 opp
  have u12 : P 14 := Classical.byContradiction fun opp => c28 u11 opp
  have u13 : ¬ P 314 := fun opp => c494 opp u11 u12 u6 u5 u7
  have u14 : ¬ P 312 := fun opp => c1352 opp u7 u12
  have u15 : ¬ P 298 := fun opp => c470 opp u11 u12 u6 u5 u7
  have u16 : ¬ P 310 := fun opp => c488 opp u11 u12 u6 u5 u7
  have u17 : ¬ P 257 := fun opp => c2547 arg2 opp u7 u12
  have u18 : P 16 := Classical.byContradiction fun opp => c27 u11 opp
  have u19 : P 17 := Classical.byContradiction fun opp => c35 u18 opp
  have u20 : P 12 := Classical.byContradiction fun opp => c23 u10 opp
  have u21 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u22 : P 21 := Classical.byContradiction fun opp => c41 u21 opp
  have u23 : P 23 := Classical.byContradiction fun opp => c42 u22 opp
  have u24 : P 26 := Classical.byContradiction fun opp => c45 u23 opp
  have u25 : P 30 := Classical.byContradiction fun opp => c50 u24 opp
  have u26 : P 31 := Classical.byContradiction fun opp => c57 u25 opp
  have u27 : ¬ P 264 := fun opp => c417 opp arg3 u20 u12 u19 u26
  have u28 : ¬ P 259 := fun opp => c1542 opp u12 u20
  have u29 : ¬ P 271 := fun opp => c1505 opp u19 u20
  have u30 : ¬ P 274 := fun opp => c432 opp arg3 u20 u12 u19 u26
  have u31 : ¬ P 265 := fun opp => c2546 arg2 opp u25 u20
  have u32 : ¬ P 268 := fun opp => c423 opp arg3 u20 u12 u19 u26
  have u33 : ¬ P 267 := fun opp => c1519 opp u19 u12
  have u34 : ¬ P 258 := fun opp => c408 opp arg3 u20 u12 u19 u26
  have u35 : ¬ P 272 := fun opp => c1503 opp u26 u20
  have u36 : ¬ P 262 := fun opp => c414 opp arg3 u20 u12 u19 u26
  have u37 : ¬ P 266 := fun opp => c420 opp arg3 u20 u12 u19 u26
  have u38 : ¬ P 256 := fun opp => c405 opp arg3 u20 u12 u19 u26
  have u39 : ¬ P 255 := fun opp => c1565 opp u12 u20
  have u40 : ¬ P 260 := fun opp => c411 opp arg3 u20 u12 u19 u26
  have u41 : ¬ P 270 := fun opp => c426 opp arg3 u20 u12 u19 u26
  have u42 : ¬ P 261 := fun opp => c1275 arg2 opp u25
  have u43 : ¬ P 263 := fun opp => c1531 opp u19 u20
  have u44 : ¬ P 269 := fun opp => c1274 arg2 opp u25
  have u45 : P 273 := Classical.byContradiction fun opp => c402 u39 u38 u17 u34 u28 u40 u42 u36 u43 u27 u31 u37 u33 u32 u44 u41 u29 u35 opp u30
  have u46 : ¬ P 289 := fun opp => c1444 opp u45 u5
  have u47 : ¬ P 297 := fun opp => c3136 opp u45 u46 u10
  have u48 : ¬ P 306 := fun opp => c482 opp u11 u12 u6 u5 u7
  have u49 : ¬ P 305 := fun opp => c1271 arg2 opp u25
  have u50 : ¬ P 304 := fun opp => c479 opp u11 u12 u6 u5 u7
  have u51 : ¬ P 308 := fun opp => c485 opp u11 u12 u6 u5 u7
  have u52 : ¬ P 299 := fun opp => c471 opp u11 u12 u6 u5 u7
  have u53 : ¬ P 296 := fun opp => c467 opp u11 u12 u6 u5 u7
  have u54 : ¬ P 295 := fun opp => c465 opp u11 u12 u6 u5 u7
  have u55 : ¬ P 300 := fun opp => c473 opp u11 u12 u6 u5 u7
  have u56 : ¬ P 303 := fun opp => c1390 opp u5 u12
  have u57 : ¬ P 309 := fun opp => c2545 arg2 opp u25 u5
  have u58 : ¬ P 302 := fun opp => c476 opp u11 u12 u6 u5 u7
  have u59 : ¬ P 294 := fun opp => c463 opp u10 u20 u6 u1 u2
  have u60 : ¬ P 288 := fun opp => c454 opp u10 u20 u6 u1 u2
  have u61 : ¬ P 286 := fun opp => c451 opp u10 u20 u6 u1 u2
  have u62 : ¬ P 284 := fun opp => c448 opp u10 u20 u6 u1 u2
  have u63 : ¬ P 293 := fun opp => c1434 opp u45 u5
  have u64 : ¬ P 283 := fun opp => c1458 opp u1 u20
  have u65 : ¬ P 291 := fun opp => c1440 opp u1 u20
  have u66 : ¬ P 292 := fun opp => c1438 opp u2 u20
  have u67 : ¬ P 278 := fun opp => c439 opp u10 u20 u6 u1 u2
  have u68 : ¬ P 281 := fun opp => c765 arg2 opp
  have u69 : ¬ P 282 := fun opp => c445 opp u10 u20 u6 u1 u2
  have u70 : ¬ P 276 := fun opp => c436 opp u10 u20 u6 u1 u2
  have u71 : ¬ P 275 := fun opp => c434 opp u10 u20 u6 u1 u2
  have u72 : ¬ P 280 := fun opp => c442 opp u10 u20 u6 u1 u2
  have u73 : ¬ P 279 := fun opp => c440 opp u10 u20 u6 u1 u2
  have u74 : ¬ P 285 := fun opp => c1273 arg2 opp u25
  have u75 : ¬ P 290 := fun opp => c457 opp u10 u20 u6 u1 u2
  have u76 : P 277 := Classical.byContradiction fun opp => c433 u71 u70 opp u67 u73 u72 u68 u69 u64 u62 u74 u61 u0 u60 u46 u75 u65 u66 u63 u59
  have u77 : ¬ P 301 := fun opp => c2580 opp u76 u25 u10
  have u78 : P 313 := Classical.byContradiction fun opp => c464 u54 u53 u47 u15 u52 u55 u77 u58 u56 u50 u49 u48 u3 u51 u57 u16 u4 u14 opp u13
  have u79 : ¬ P 4 := fun opp => c3064 u78 opp
  have u80 : ¬ P 245 := fun opp => c768 u78 opp
  have u81 : ¬ P 249 := fun opp => c1492 u45 opp u5
  have u82 : ¬ P 253 := fun opp => c776 u45 opp
  have u83 : ¬ P 81 := fun opp => c3106 opp arg3
  have u84 : ¬ P 2 := fun opp => c3105 opp arg3
  have u85 : ¬ P 1 := fun opp => c3 opp u84
  have u86 : ¬ P 0 := fun opp => c1 opp u85
  have u87 : ¬ P 85 := fun opp => c2246 opp u20 u86
  have u88 : ¬ P 86 := fun opp => c2242 opp u20 u86
  have u89 : ¬ P 89 := fun opp => c2229 opp u20 u86
  have u90 : ¬ P 90 := fun opp => c2223 opp u20 u86
  have u91 : ¬ P 94 := fun opp => c2206 opp u10 u84
  have u92 : ¬ P 250 := fun opp => c395 opp arg3 u10 u11 u18 u25
  have u93 : ¬ P 246 := fun opp => c389 opp arg3 u10 u11 u18 u25
  have u94 : ¬ P 242 := fun opp => c383 opp arg3 u10 u11 u18 u25
  have u95 : ¬ P 254 := fun opp => c401 opp arg3 u10 u11 u18 u25
  have u96 : ¬ P 238 := fun opp => c377 opp arg3 u10 u11 u18 u25
  have u97 : ¬ P 248 := fun opp => c392 opp arg3 u10 u11 u18 u25
  have u98 : ¬ P 244 := fun opp => c386 opp arg3 u10 u11 u18 u25
  have u99 : ¬ P 240 := fun opp => c380 opp arg3 u10 u11 u18 u25
  have u100 : ¬ P 236 := fun opp => c374 opp arg3 u10 u11 u18 u25
  have u101 : ¬ P 252 := fun opp => c1581 opp u25 u10
  have u102 : ¬ P 243 := fun opp => c1619 opp u18 u10
  have u103 : ¬ P 251 := fun opp => c1583 opp u18 u10
  have u104 : ¬ P 247 := fun opp => c1599 opp u18 u11
  have u105 : ¬ P 235 := fun opp => c1668 opp u11 u10
  have u106 : ¬ P 239 := fun opp => c1642 opp u11 u10
  have u107 : P 22 := Classical.byContradiction fun opp => c43 u22 opp
  have u108 : ¬ P 241 := fun opp => c2671 opp arg0 u84 arg1
  have u109 : P 64 := Classical.byContradiction fun opp => c3161 arg1 opp arg0 arg2 arg3
  have u110 : P 237 := Classical.byContradiction fun opp => c371 u105 u100 opp u96 u106 u99 u108 u94 u102 u98 u80 u93 u104 u97 u81 u92 u103 u101 u82 u95
  have u111 : ¬ P 341 := fun opp => c1205 opp u109 arg3
  have u112 : ¬ P 84 := fun opp => c2248 opp u109 u8
  have u113 : ¬ P 337 := fun opp => c760 opp u110
  have u114 : ¬ P 8 := fun opp => c3163 opp u113 u111 u78 u45 u21
  have u115 : ¬ P 6 := fun opp => c13 opp u114
  have u116 : ¬ P 7 := fun opp => c15 opp u114
  have u117 : ¬ P 91 := fun opp => c1497 u45 opp u114
  have u118 : ¬ P 83 := fun opp => c2605 u45 opp u85 u114
  have u119 : ¬ P 87 := fun opp => c2604 u45 opp u79 u114
  have u120 : ¬ P 3 := fun opp => c6 opp u115
  have u121 : ¬ P 80 := fun opp => c2263 opp u120 u115
  have u122 : ¬ P 76 := fun opp => c2279 opp u120 u115
  have u123 : ¬ P 79 := fun opp => c2265 opp u86 u115
  have u124 : ¬ P 75 := fun opp => c2281 opp u86 u115
  have u125 : ¬ P 93 := fun opp => c2211 opp u107 u115
  have u126 : ¬ P 349 := fun opp => c2515 opp arg0 u79 u116
  have u127 : ¬ P 353 := fun opp => c2838 opp arg0 u25 u79 u116
  have u128 : ¬ P 82 := fun opp => c2256 opp u107 u120
  have u129 : ¬ P 78 := fun opp => c2269 opp u20 u120
  have u130 : ¬ P 77 := fun opp => c2276 opp u20 u120
  have u131 : P 345 := Classical.byContradiction fun opp => c3144 u110 opp u127 u126 u21
  have u132 : ¬ P 92 := fun opp => c2524 u131 u110 opp arg3
  have u133 : ¬ P 88 := fun opp => c2527 u131 opp u9 arg3
  exact c123 u124 u122 u130 u129 u123 u121 u83 u128 u118 u112 u87 u88 u119 u133 u89 u90 u117 u132 u125 u91

private theorem r3165 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3106 : C3106 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
    (c2524 : C2524 P)
    (c2527 : C2527 P)
    (c123 : C123 P)
    : C3165 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : ¬ P 81 := fun opp => c3106 opp arg14
  have u2 : P 11 := Classical.byContradiction fun opp => c20 arg14 opp
  have u3 : P 12 := Classical.byContradiction fun opp => c23 u2 opp
  have u4 : ¬ P 2 := fun opp => c3105 opp arg14
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 0 := fun opp => c1 opp u5
  have u7 : ¬ P 85 := fun opp => c2246 opp u3 u6
  have u8 : ¬ P 86 := fun opp => c2242 opp u3 u6
  have u9 : ¬ P 89 := fun opp => c2229 opp u3 u6
  have u10 : ¬ P 90 := fun opp => c2223 opp u3 u6
  have u11 : ¬ P 94 := fun opp => c2206 opp u2 u4
  have u12 : ¬ P 92 := fun opp => c2524 arg0 arg1 opp arg14
  have u13 : ¬ P 88 := fun opp => c2527 arg0 opp u0 arg14
  exact c123 arg6 arg8 arg2 arg3 arg7 arg9 u1 arg4 arg11 arg13 u7 u8 arg10 u13 u9 u10 arg12 u12 arg5 u11

private theorem r3166 (P : Nat → Prop)
    (c3106 : C3106 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2206 : C2206 P)
    (c832 : C832 P)
    (c2232 : C2232 P)
    (c123 : C123 P)
    : C3166 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u0 : ¬ P 81 := fun opp => c3106 opp arg13
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg13 opp
  have u2 : P 12 := Classical.byContradiction fun opp => c23 u1 opp
  have u3 : ¬ P 2 := fun opp => c3105 opp arg13
  have u4 : ¬ P 1 := fun opp => c3 opp u3
  have u5 : ¬ P 0 := fun opp => c1 opp u4
  have u6 : ¬ P 85 := fun opp => c2246 opp u2 u5
  have u7 : ¬ P 86 := fun opp => c2242 opp u2 u5
  have u8 : ¬ P 89 := fun opp => c2229 opp u2 u5
  have u9 : ¬ P 90 := fun opp => c2223 opp u2 u5
  have u10 : ¬ P 94 := fun opp => c2206 opp u1 u3
  have u11 : ¬ P 92 := fun opp => c832 opp arg0
  have u12 : ¬ P 88 := fun opp => c2232 opp arg0 u2
  exact c123 arg5 arg7 arg1 arg2 arg6 arg8 u0 arg3 arg10 arg12 u6 u7 arg9 u12 u8 u9 arg11 u11 arg4 u10

private theorem r3167 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c2248 : C2248 P)
    (c3166 : C3166 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c19 : C19 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c1664 : C1664 P)
    (c3165 : C3165 P)
    (c61 : C61 P)
    (c2516 : C2516 P)
    (c2839 : C2839 P)
    (c3144 : C3144 P)
    : C3167 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : ¬ P 84 := fun opp => c2248 opp arg12 u0
  have u2 : ¬ P 52 := fun opp => c3166 opp arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 u1 arg21
  have u3 : ¬ P 2 := fun opp => c3105 opp arg21
  have u4 : ¬ P 1 := fun opp => c3 opp u3
  have u5 : ¬ P 0 := fun opp => c1 opp u4
  have u6 : ¬ P 49 := fun opp => c2362 opp arg21 u5
  have u7 : ¬ P 50 := fun opp => c2359 opp arg21 u5
  have u8 : ¬ P 37 := fun opp => c2388 opp arg21 u4
  have u9 : ¬ P 38 := fun opp => c2386 opp arg21 u4
  have u10 : ¬ P 53 := fun opp => c2353 opp arg21 u4
  have u11 : ¬ P 54 := fun opp => c2351 opp arg21 u4
  have u12 : P 20 := Classical.byContradiction fun opp => c19 arg21 opp
  have u13 : ¬ P 41 := fun opp => c2380 opp u12 u4
  have u14 : ¬ P 42 := fun opp => c2378 opp u12 u4
  have u15 : ¬ P 45 := fun opp => c2371 opp u12 u4
  have u16 : ¬ P 46 := fun opp => c2368 opp u12 u4
  have u17 : P 21 := Classical.byContradiction fun opp => c41 u12 opp
  have u18 : P 23 := Classical.byContradiction fun opp => c42 u17 opp
  have u19 : P 26 := Classical.byContradiction fun opp => c45 u18 opp
  have u20 : P 30 := Classical.byContradiction fun opp => c50 u19 opp
  have u21 : ¬ P 48 := fun opp => c1664 arg0 arg12 opp
  have u22 : ¬ P 345 := fun opp => c3165 opp arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 u1 arg21
  have u23 : P 43 := Classical.byContradiction fun opp => c61 arg17 arg19 u8 u9 arg18 arg20 u13 u14 opp arg15 u15 u16 arg16 u21 u6 u7 arg13 u2 u10 u11
  have u24 : ¬ P 349 := fun opp => c2516 opp u23 u4 arg14
  have u25 : ¬ P 353 := fun opp => c2839 opp u23 u20 u4 arg14
  exact c3144 arg0 u22 u25 u24 u12

private theorem r3168 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3000 : C3000 P)
    (c2999 : C2999 P)
    (c2248 : C2248 P)
    (c1500 : C1500 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c1492 : C1492 P)
    (c776 : C776 P)
    (c3106 : C3106 P)
    (c2362 : C2362 P)
    (c2359 : C2359 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2388 : C2388 P)
    (c2386 : C2386 P)
    (c2353 : C2353 P)
    (c2351 : C2351 P)
    (c19 : C19 P)
    (c2380 : C2380 P)
    (c2378 : C2378 P)
    (c2371 : C2371 P)
    (c2368 : C2368 P)
    (c2206 : C2206 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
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
    (c22 : C22 P)
    (c27 : C27 P)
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
    (c1097 : C1097 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1139 : C1139 P)
    (c1128 : C1128 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c13 : C13 P)
    (c1078 : C1078 P)
    (c1497 : C1497 P)
    (c2605 : C2605 P)
    (c2604 : C2604 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2211 : C2211 P)
    (c2256 : C2256 P)
    (c2269 : C2269 P)
    (c2276 : C2276 P)
    (c3166 : C3166 P)
    (c3167 : C3167 P)
    (c371 : C371 P)
    (c1637 : C1637 P)
    (c61 : C61 P)
    (c2233 : C2233 P)
    (c2475 : C2475 P)
    (c123 : C123 P)
    (c2485 : C2485 P)
    (c2481 : C2481 P)
    (c557 : C557 P)
    : C3168 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : ¬ P 84 := fun opp => c2248 opp arg1 u1
  have u4 : ¬ P 51 := fun opp => c1500 arg8 opp arg2
  have u5 : ¬ P 2 := fun opp => c3105 opp arg10
  have u6 : ¬ P 1 := fun opp => c3 opp u5
  have u7 : ¬ P 0 := fun opp => c1 opp u6
  have u8 : ¬ P 35 := fun opp => c2393 opp u7 arg5
  have u9 : ¬ P 39 := fun opp => c2385 opp u7 arg5
  have u10 : ¬ P 36 := fun opp => c2391 opp u6 arg5
  have u11 : ¬ P 40 := fun opp => c2383 opp u6 arg5
  have u12 : ¬ P 249 := fun opp => c1492 arg8 opp u0
  have u13 : ¬ P 253 := fun opp => c776 arg8 opp
  have u14 : ¬ P 81 := fun opp => c3106 opp arg10
  have u15 : ¬ P 49 := fun opp => c2362 opp arg10 u7
  have u16 : ¬ P 50 := fun opp => c2359 opp arg10 u7
  have u17 : P 11 := Classical.byContradiction fun opp => c20 arg10 opp
  have u18 : P 12 := Classical.byContradiction fun opp => c23 u17 opp
  have u19 : ¬ P 85 := fun opp => c2246 opp u18 u7
  have u20 : ¬ P 86 := fun opp => c2242 opp u18 u7
  have u21 : ¬ P 89 := fun opp => c2229 opp u18 u7
  have u22 : ¬ P 90 := fun opp => c2223 opp u18 u7
  have u23 : ¬ P 37 := fun opp => c2388 opp arg10 u6
  have u24 : ¬ P 38 := fun opp => c2386 opp arg10 u6
  have u25 : ¬ P 53 := fun opp => c2353 opp arg10 u6
  have u26 : ¬ P 54 := fun opp => c2351 opp arg10 u6
  have u27 : P 20 := Classical.byContradiction fun opp => c19 arg10 opp
  have u28 : ¬ P 41 := fun opp => c2380 opp u27 u6
  have u29 : ¬ P 42 := fun opp => c2378 opp u27 u6
  have u30 : ¬ P 45 := fun opp => c2371 opp u27 u6
  have u31 : ¬ P 46 := fun opp => c2368 opp u27 u6
  have u32 : ¬ P 94 := fun opp => c2206 opp u17 u5
  have u33 : P 21 := Classical.byContradiction fun opp => c41 u27 opp
  have u34 : P 23 := Classical.byContradiction fun opp => c42 u33 opp
  have u35 : P 26 := Classical.byContradiction fun opp => c45 u34 opp
  have u36 : P 30 := Classical.byContradiction fun opp => c50 u35 opp
  have u37 : P 31 := Classical.byContradiction fun opp => c57 u36 opp
  have u38 : P 22 := Classical.byContradiction fun opp => c43 u33 opp
  have u39 : P 24 := Classical.byContradiction fun opp => c46 u34 opp
  have u40 : P 27 := Classical.byContradiction fun opp => c51 u35 opp
  have u41 : ¬ P 358 := fun opp => c563 opp u27 u38 u39 u40 u37
  have u42 : ¬ P 374 := fun opp => c587 opp u27 u38 u39 u40 u37
  have u43 : ¬ P 372 := fun opp => c584 opp u27 u38 u39 u40 u37
  have u44 : ¬ P 370 := fun opp => c581 opp u27 u38 u39 u40 u37
  have u45 : ¬ P 368 := fun opp => c578 opp u27 u38 u39 u40 u37
  have u46 : ¬ P 366 := fun opp => c575 opp u27 u38 u39 u40 u37
  have u47 : ¬ P 364 := fun opp => c572 opp u27 u38 u39 u40 u37
  have u48 : ¬ P 362 := fun opp => c569 opp u27 u38 u39 u40 u37
  have u49 : ¬ P 360 := fun opp => c566 opp u27 u38 u39 u40 u37
  have u50 : ¬ P 356 := fun opp => c560 opp u27 u38 u39 u40 u37
  have u51 : ¬ P 363 := fun opp => c1112 opp u40 u38
  have u52 : ¬ P 371 := fun opp => c1086 opp u40 u38
  have u53 : P 13 := Classical.byContradiction fun opp => c22 u17 opp
  have u54 : P 16 := Classical.byContradiction fun opp => c27 u53 opp
  have u55 : ¬ P 250 := fun opp => c395 opp arg10 u17 u53 u54 u36
  have u56 : ¬ P 246 := fun opp => c389 opp arg10 u17 u53 u54 u36
  have u57 : ¬ P 242 := fun opp => c383 opp arg10 u17 u53 u54 u36
  have u58 : ¬ P 254 := fun opp => c401 opp arg10 u17 u53 u54 u36
  have u59 : ¬ P 238 := fun opp => c377 opp arg10 u17 u53 u54 u36
  have u60 : ¬ P 248 := fun opp => c392 opp arg10 u17 u53 u54 u36
  have u61 : ¬ P 244 := fun opp => c386 opp arg10 u17 u53 u54 u36
  have u62 : ¬ P 240 := fun opp => c380 opp arg10 u17 u53 u54 u36
  have u63 : ¬ P 236 := fun opp => c374 opp arg10 u17 u53 u54 u36
  have u64 : ¬ P 252 := fun opp => c1581 opp u36 u17
  have u65 : ¬ P 367 := fun opp => c1097 opp u40 u39
  have u66 : ¬ P 243 := fun opp => c1619 opp u54 u17
  have u67 : ¬ P 251 := fun opp => c1583 opp u54 u17
  have u68 : ¬ P 355 := fun opp => c1139 opp u39 u38
  have u69 : ¬ P 359 := fun opp => c1128 opp u39 u38
  have u70 : ¬ P 247 := fun opp => c1599 opp u54 u53
  have u71 : ¬ P 235 := fun opp => c1668 opp u53 u17
  have u72 : ¬ P 239 := fun opp => c1642 opp u53 u17
  have u73 : ¬ P 6 := fun opp => c13 opp arg0
  have u74 : ¬ P 373 := fun opp => c1078 opp arg8 arg0
  have u75 : ¬ P 91 := fun opp => c1497 arg8 opp arg0
  have u76 : ¬ P 83 := fun opp => c2605 arg8 opp u6 arg0
  have u77 : ¬ P 87 := fun opp => c2604 arg8 opp arg5 arg0
  have u78 : ¬ P 3 := fun opp => c6 opp u73
  have u79 : ¬ P 80 := fun opp => c2263 opp u78 u73
  have u80 : ¬ P 76 := fun opp => c2279 opp u78 u73
  have u81 : ¬ P 79 := fun opp => c2265 opp u7 u73
  have u82 : ¬ P 75 := fun opp => c2281 opp u7 u73
  have u83 : ¬ P 93 := fun opp => c2211 opp u38 u73
  have u84 : ¬ P 82 := fun opp => c2256 opp u38 u78
  have u85 : ¬ P 78 := fun opp => c2269 opp u18 u78
  have u86 : ¬ P 77 := fun opp => c2276 opp u18 u78
  have u87 : ¬ P 52 := fun opp => c3166 opp u86 u85 u84 u83 u82 u81 u80 u79 u77 u76 u75 u3 arg10
  have u88 : ¬ P 237 := fun opp => c3167 opp u86 u85 u84 u83 u82 u81 u80 u79 u77 u76 u75 arg1 u4 arg2 arg3 arg4 u8 u9 u10 u11 arg10
  have u89 : P 241 := Classical.byContradiction fun opp => c371 u71 u63 u88 u59 u72 u62 opp u57 u66 u61 arg6 u56 u70 u60 u12 u55 u67 u64 u13 u58
  have u90 : ¬ P 43 := fun opp => c1637 u89 opp u5
  have u91 : P 48 := Classical.byContradiction fun opp => c61 u8 u10 u23 u24 u9 u11 u28 u29 u90 arg3 u30 u31 arg4 opp u15 u16 u4 u87 u25 u26
  have u92 : ¬ P 88 := fun opp => c2233 opp u91 u40
  have u93 : ¬ P 369 := fun opp => c2475 opp u89 u91 u2
  have u94 : P 92 := Classical.byContradiction fun opp => c123 u82 u80 u86 u85 u81 u79 u14 u84 u76 u3 u19 u20 u77 u92 u21 u22 u75 opp u83 u32
  have u95 : ¬ P 361 := fun opp => c2485 opp arg7 u89 u94
  have u96 : ¬ P 365 := fun opp => c2481 opp u89 u94 u2
  exact c557 u68 u50 arg9 u41 u69 u49 u95 u48 u51 u47 u96 u46 u65 u45 u93 u44 u52 u43 u74 u42

private theorem r3169 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c1698 : C1698 P)
    (c1686 : C1686 P)
    (c17 : C17 P)
    (c1679 : C1679 P)
    (c1683 : C1683 P)
    (c1709 : C1709 P)
    (c1720 : C1720 P)
    (c1732 : C1732 P)
    (c1704 : C1704 P)
    (c1712 : C1712 P)
    (c1717 : C1717 P)
    (c1718 : C1718 P)
    (c1724 : C1724 P)
    (c1729 : C1729 P)
    (c1730 : C1730 P)
    (c1695 : C1695 P)
    (c1693 : C1693 P)
    (c340 : C340 P)
    : C3169 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : ¬ P 226 := fun opp => c1698 opp u1 arg1
  have u3 : ¬ P 230 := fun opp => c1686 opp u1 arg1
  have u4 : P 9 := Classical.byContradiction fun opp => c17 arg0 opp
  have u5 : ¬ P 232 := fun opp => c1679 opp u0 arg0
  have u6 : ¬ P 231 := fun opp => c1683 opp u1 arg0
  have u7 : ¬ P 223 := fun opp => c1709 opp u1 arg0
  have u8 : ¬ P 219 := fun opp => c1720 opp u4 arg0
  have u9 : ¬ P 215 := fun opp => c1732 opp u4 arg0
  have u10 : ¬ P 224 := fun opp => c1704 opp arg0 arg1
  have u11 : ¬ P 222 := fun opp => c1712 opp arg0 arg1
  have u12 : ¬ P 221 := fun opp => c1717 opp arg0 arg1
  have u13 : ¬ P 220 := fun opp => c1718 opp arg0 arg1
  have u14 : ¬ P 218 := fun opp => c1724 opp arg0 arg1
  have u15 : ¬ P 217 := fun opp => c1729 opp arg0 arg1
  have u16 : ¬ P 216 := fun opp => c1730 opp arg0 arg1
  have u17 : ¬ P 227 := fun opp => c1695 opp u1 u4
  have u18 : ¬ P 228 := fun opp => c1693 opp u4 arg1
  exact c340 u9 u16 u15 u14 u8 u13 u12 u11 u7 u10 arg4 u2 u17 u18 arg3 u3 u6 u5 arg2 arg5

private theorem r3170 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c3106 : C3106 P)
    (c20 : C20 P)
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
    (c2312 : C2312 P)
    (c2337 : C2337 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c2233 : C2233 P)
    (c2306 : C2306 P)
    (c123 : C123 P)
    (c92 : C92 P)
    (c831 : C831 P)
    : C3170 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : ¬ P 2 := fun opp => c3105 opp arg18
  have u2 : ¬ P 1 := fun opp => c3 opp u1
  have u3 : ¬ P 0 := fun opp => c1 opp u2
  have u4 : ¬ P 55 := fun opp => c2349 opp u3 arg17
  have u5 : ¬ P 59 := fun opp => c2333 opp u3 arg17
  have u6 : ¬ P 56 := fun opp => c2347 opp u1 arg17
  have u7 : ¬ P 60 := fun opp => c2331 opp u1 arg17
  have u8 : ¬ P 81 := fun opp => c3106 opp arg18
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg18 opp
  have u10 : ¬ P 69 := fun opp => c2303 opp u9 u3
  have u11 : ¬ P 70 := fun opp => c2298 opp u9 u3
  have u12 : P 12 := Classical.byContradiction fun opp => c23 u9 opp
  have u13 : ¬ P 85 := fun opp => c2246 opp u12 u3
  have u14 : ¬ P 86 := fun opp => c2242 opp u12 u3
  have u15 : ¬ P 89 := fun opp => c2229 opp u12 u3
  have u16 : ¬ P 90 := fun opp => c2223 opp u12 u3
  have u17 : P 20 := Classical.byContradiction fun opp => c19 arg18 opp
  have u18 : P 21 := Classical.byContradiction fun opp => c41 u17 opp
  have u19 : ¬ P 61 := fun opp => c2328 opp u18 u1
  have u20 : ¬ P 65 := fun opp => c2316 opp u18 u1
  have u21 : ¬ P 57 := fun opp => c2344 opp u9 u1
  have u22 : ¬ P 73 := fun opp => c2290 opp u9 u1
  have u23 : ¬ P 74 := fun opp => c2285 opp u9 u1
  have u24 : ¬ P 94 := fun opp => c2206 opp u9 u1
  have u25 : ¬ P 66 := fun opp => c2312 opp u18 u1
  have u26 : ¬ P 58 := fun opp => c2337 opp u9 u1
  have u27 : P 23 := Classical.byContradiction fun opp => c42 u18 opp
  have u28 : P 26 := Classical.byContradiction fun opp => c45 u27 opp
  have u29 : P 27 := Classical.byContradiction fun opp => c51 u28 opp
  have u30 : ¬ P 88 := fun opp => c2233 opp arg0 u29
  have u31 : ¬ P 68 := fun opp => c2306 opp arg0 u28
  have u32 : P 92 := Classical.byContradiction fun opp => c123 arg6 arg8 arg2 arg3 arg7 arg9 u8 arg4 arg12 arg1 u13 u14 arg11 u30 u15 u16 arg13 opp arg5 u24
  have u33 : P 72 := Classical.byContradiction fun opp => c92 u4 u6 u21 u26 u5 u7 u19 u0 arg15 arg10 u20 u25 arg14 u31 u10 u11 arg16 opp u22 u23
  exact c831 u32 u33

theorem deriveD6 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
    (hB11 : B11 P)
    (hB12 : B12 P)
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
    (hB24 : B24 P)
    (hB25 : B25 P)
    (hB26 : B26 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB3 : B3 P)
    (hB30 : B30 P)
    (hB31 : B31 P)
    (hB32 : B32 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB38 : B38 P)
    (hB4 : B4 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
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
    (hB7 : B7 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD4 : D4 P)
    (hD5 : D5 P)
    : D6 P := by
  have c3139 := r3139 P hD3.c3009 hD3.c3005 hB0.c17 hB37.c1695 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB22.c1007 hB22.c1008 hB54.c2449 hD5.c3138 hB37.c1687 hB37.c1698 hB37.c1693 hB37.c1704 hB38.c1712 hB38.c1718 hB38.c1724 hB38.c1730 hB7.c340
  have c3140 := r3140 P hD2.c3000 hD2.c2999 hD3.c3009 hD3.c3011 hD3.c3012 hD1.c2943 hD3.c3014 hD3.c3005 hD5.c3137 hB0.c20 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB27.c1254 hD5.c3113 hD5.c3136 hB27.c1259 hB27.c1252 hB25.c1132 hD5.c3105 hB37.c1671 hB1.c57 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB22.c997 hB21.c976 hB21.c975 hB24.c1097 hB0.c22 hB0.c28 hB30.c1390 hB30.c1352 hB25.c1139 hB25.c1128 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB10.c471 hB10.c465 hB0.c17 hB37.c1679 hB37.c1683 hB37.c1709 hB38.c1720 hB38.c1732 hD5.c3107 hD5.c3132 hB23.c1077 hB37.c1695 hB24.c1116 hB55.c2478 hB12.c557 hB54.c2471 hB54.c2473 hB10.c464 hD2.c2970 hB54.c2436 c3139 hB13.c619 hB16.c739 hB22.c1000 hB62.c2834 hD5.c3138 hB37.c1687 hB37.c1698 hB37.c1693 hB37.c1704 hB38.c1712 hB38.c1718 hB38.c1724 hB38.c1730 hB7.c340
  have c3141 := r3141 P hD3.c3037 c3140 hB0.c15 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1499 hB0.c20 hB51.c2303 hB51.c2298 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB0.c42 hB0.c45 hB51.c2319 hB62.c2808 hB2.c92
  have c3142 := r3142 P c3140 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2604 hB0.c20 hB0.c23 hB0.c6 hB50.c2276 hB50.c2269 hB0.c19 hB0.c41 hB0.c43 hB50.c2256 hB49.c2211 hD5.c3105 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB57.c2605 hB33.c1497 hD5.c3106 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB18.c832 hB49.c2232 hB2.c123
  have c3143 := r3143 P c3140 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2604 hB0.c20 hB0.c23 hB0.c6 hB50.c2276 hB50.c2269 hB0.c19 hB0.c41 hB0.c43 hB50.c2256 hB49.c2211 hD5.c3105 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB57.c2605 hB33.c1497 hD5.c3106 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB18.c831 hB49.c2231 hB2.c123
  have c3144 := r3144 P hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB25.c1156 hB26.c1197 hB25.c1158 hB26.c1178 hB27.c1222 hB26.c1211 hB16.c760 hB26.c1202 hB11.c526
  have c3145 := r3145 P hD2.c2999 c3143 c3141 c3142 hD5.c3105 hB0.c3 hB0.c1 c3140 hB0.c13 hB0.c11 hB0.c8 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hD5.c3113 hB0.c15 hB33.c1500 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB0.c19 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB36.c1637 hB59.c2671 hB1.c61 hB54.c2475
  have c3146 := r3146 P hD1.c2943 hD3.c3005 hD2.c2999 hD2.c3001 hD3.c3011 hD3.c3012 hD3.c3037 hD1.c2944 hD3.c3009 hB0.c19 hD5.c3113 c3140 hB55.c2507 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB1.c46 hB24.c1097 hB1.c50 hB1.c57 hB0.c43 hB12.c563 hB13.c587 hB23.c1078 hB12.c560 hB12.c575 hB12.c578 hB12.c569 hB25.c1139 hB25.c1128 hB12.c566 hB24.c1112 hB12.c581 hB25.c1132 hB24.c1086 hB12.c572 hB12.c584 hB24.c1116 hB55.c2478 hB12.c557 hB24.c1089 hB54.c2470 c3144 hB55.c2476 hB0.c15 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB42.c1910 hB42.c1892 hB53.c2391 hB52.c2383 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1500 hB48.c2199 hB48.c2191 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB42.c1904 hB42.c1896 hB41.c1882 hB41.c1865 hB41.c1861 hB33.c1499 hB41.c1846 hB40.c1841 hB42.c1908 hB41.c1890 hD5.c3137 hB27.c1254 hD5.c3136 hB33.c1492 hB17.c776 hB27.c1252 hD5.c3128 hB51.c2303 hB51.c2298 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB40.c1817 hB51.c2328 hB51.c2316 hB48.c2197 hB48.c2193 hB52.c2344 hB50.c2290 hB50.c2285 hB48.c2186 hB51.c2312 hB51.c2337 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB26.c1197 hB25.c1158 hB0.c28 hB30.c1390 hB30.c1352 hB35.c1619 hB35.c1583 hB26.c1178 hB27.c1222 hB26.c1211 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB35.c1599 hB10.c471 hB10.c465 hB37.c1668 hB36.c1642 hB22.c1001 hB54.c2447 c3142 c3143 c3141 c3145 hB8.c371 hB17.c768 hB35.c1614 hB54.c2474 hB56.c2529 hB59.c2662 hB10.c464 hB11.c526 hB1.c61 hB30.c1382 hB56.c2533 hB18.c821 hB48.c2171 hB51.c2306 hD1.c2963 hB2.c92 hB40.c1833 hB41.c1874 hB60.c2714 hB41.c1850 hB6.c278
  have c3147 := r3147 P hD2.c3003 hD3.c3005 hD2.c2999 hD1.c2944 hD3.c3009 hD3.c3011 hD3.c3012 hD3.c3010 hD1.c2943 hB0.c19 hD5.c3113 c3140 hB55.c2507 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB1.c46 hB24.c1097 hB1.c50 hB1.c57 hB0.c43 hB12.c563 hB13.c587 hB23.c1078 hB12.c560 hB12.c575 hB12.c578 hB12.c569 hB25.c1139 hB25.c1128 hB12.c566 hB24.c1112 hB12.c581 hB25.c1132 hB24.c1086 hB12.c572 hB12.c584 hB24.c1116 hB55.c2478 hB12.c557 hB24.c1089 hB54.c2470 c3144 hB55.c2476 hB19.c890 hD5.c3105 hB0.c3 hB0.c1 hB0.c13 hB0.c11 hB0.c8 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB0.c6 hB47.c2122 hB47.c2120 hB0.c20 hB0.c22 hB0.c28 hB47.c2131 hB47.c2138 hB47.c2141 hB47.c2125 hB0.c15 hB33.c1500 hB48.c2199 hB48.c2191 hB47.c2143 hB47.c2127 hD5.c3137 hB27.c1254 hD5.c3136 hB33.c1496 hB33.c1492 hB17.c776 hB27.c1252 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB46.c2108 hB46.c2105 hB46.c2089 hB46.c2085 hB48.c2197 hB48.c2193 hB45.c2066 hB48.c2186 hB19.c882 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB26.c1197 hB25.c1158 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB30.c1390 hB30.c1352 hB35.c1619 hB35.c1583 hB26.c1178 hB27.c1222 hB26.c1211 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB35.c1599 hB10.c471 hB10.c465 hB37.c1668 hB36.c1642 hB53.c2407 hB53.c2417 hB54.c2436 hB10.c464 hB21.c948 hB30.c1382 hB14.c650 hB20.c939 hB53.c2425 c3142 c3143 c3145 c3141 hB8.c371 hB35.c1609 hB35.c1614 hB56.c2529 hB59.c2662 hB11.c526 hB1.c61 hB56.c2533 hB18.c817 hB18.c821 hB46.c2093 hB48.c2171 hD1.c2963 hB46.c2114 hB61.c2761 hB4.c185
  have c3148 := r3148 P hD3.c3005 hD2.c2999 hD3.c3009 hD3.c3037 hD2.c3000 hB0.c19 hD5.c3113 c3140 hB55.c2507 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB1.c46 hB24.c1097 hB1.c50 hB1.c57 hB0.c43 hB12.c563 hB13.c587 hB23.c1078 hB12.c560 hB12.c575 hB12.c578 hB12.c569 hB25.c1139 hB25.c1128 hB12.c566 hB24.c1112 hB12.c581 hB25.c1132 hB24.c1086 hB12.c572 hB12.c584 hB24.c1116 hB55.c2478 hB12.c557 hB24.c1089 hB54.c2470 c3144 hB0.c15 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1499 hB33.c1492 hB17.c776 hB0.c20 hB51.c2303 hB51.c2298 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB21.c967 hB21.c971 hB8.c371 hB21.c968 c3145 hB2.c92 hB49.c2248
  have c3149 := r3149 P hD2.c2999 hD2.c3000 hD3.c3037 c3140 hB0.c15 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1500 hB33.c1499 hB0.c20 hB51.c2303 hB51.c2298 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB0.c19 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB0.c42 hB1.c46 hB36.c1637 hB54.c2475 hB59.c2671 c3145 hB49.c2248 hB49.c2249 hB1.c61 hB18.c838 hB51.c2305 hB2.c92
  have c3150 := r3150 P hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3010 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB19.c882 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB0.c20 hB0.c22 hB20.c920 hB53.c2425 hB14.c650
  have c3151 := r3151 P hD2.c3000 hD1.c2943 hD2.c2999 hD3.c3005 hD3.c3014 hD2.c3001 hD3.c3011 hD3.c3012 hD3.c3037 hD1.c2944 hD3.c3009 c3140 hB0.c15 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB42.c1910 hB42.c1892 hB53.c2391 hB52.c2383 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1500 hB48.c2198 hB48.c2190 hB48.c2199 hB48.c2191 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB42.c1904 hB42.c1896 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB41.c1882 hB41.c1865 hB41.c1861 hB33.c1499 hB23.c1078 hB41.c1846 hB40.c1841 hB42.c1908 hB41.c1890 hD5.c3137 hB1.c50 hB27.c1254 hD5.c3136 hB33.c1492 hB17.c776 hB27.c1252 hB25.c1132 hD5.c3128 hB51.c2303 hB51.c2298 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB48.c2167 hB48.c2163 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB40.c1817 hB51.c2328 hB51.c2316 hB48.c2197 hB48.c2193 hB47.c2153 hB47.c2148 hB52.c2344 hB50.c2290 hB50.c2285 hB48.c2189 hB48.c2186 hB48.c2178 hB48.c2175 hB51.c2312 hB51.c2337 hB1.c57 hB0.c43 hB1.c46 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB22.c997 hB21.c976 hB21.c975 hB24.c1097 hB26.c1197 hB25.c1158 hB0.c28 hB30.c1390 hB30.c1352 hB35.c1619 hB35.c1583 hB25.c1139 hB25.c1128 hB26.c1178 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB27.c1222 hB26.c1211 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB35.c1599 hB10.c471 hB10.c465 hB37.c1668 hB36.c1642 hB24.c1116 hB55.c2478 hB55.c2507 hD4.c3045 hB12.c557 hB19.c890 hB24.c1089 hB54.c2470 hB55.c2476 c3144 c3146 c3147 c3148 hB13.c619 c3149 hB8.c371 hB17.c768 hB35.c1614 hB53.c2412 hB54.c2474 hB56.c2529 hB59.c2662 hB10.c464 hB11.c526 hB21.c948 hB30.c1382 c3150 c3142 c3143 c3141 hB1.c61 hB18.c821 hB48.c2171 hB51.c2306 hB56.c2533 hB3.c154 hB2.c92 hB40.c1833 hB41.c1874 hB60.c2714 hB41.c1850 hB54.c2450 hB6.c278
  have c3152 := r3152 P hD3.c3037 hB0.c20 hD5.c3105 hB0.c3 hB0.c1 hB51.c2303 hB51.c2298 hB0.c22 hB48.c2167 hB48.c2163 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB48.c2197 hB48.c2193 hB47.c2153 hB47.c2148 hB52.c2344 hB50.c2290 hB50.c2285 hB0.c42 hB48.c2189 hB48.c2186 hB48.c2178 hB48.c2175 hB51.c2312 hB51.c2337 hB0.c45 hB18.c821 hB48.c2171 hB51.c2306 hB3.c154 hB2.c92 hB48.c2181
  have c3153 := r3153 P hD3.c3005 hD3.c3009 c3149 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB54.c2470 hB24.c1089 c3140 hB0.c13 hB0.c11 hB0.c15 hD5.c3113 hB33.c1492 hB17.c776 hD5.c3105 hB0.c3 hB0.c1 hB0.c20 hB0.c22 hB0.c27 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB55.c2516 hB59.c2662 c3144 hB8.c371
  have c3154 := r3154 P hD3.c3005 hD3.c3009 c3149 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB54.c2470 hB24.c1089 c3140 hB0.c13 hB0.c11 hB0.c8 hB0.c15 hD5.c3113 hB33.c1492 hB17.c776 hB0.c20 hB0.c22 hB0.c27 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB35.c1614 hB55.c2515 hB8.c371 c3144
  have c3155 := r3155 P hD2.c3000 c3140 hB0.c15 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB48.c2198 hB48.c2190 hB48.c2199 hB48.c2191 hB33.c1499 hB0.c20 hB0.c22 hB48.c2167 hB48.c2163 hB48.c2197 hB48.c2193 hB47.c2153 hB47.c2148 hB0.c19 hB0.c41 hB0.c42 hB48.c2189 hB48.c2186 hB48.c2178 hB48.c2175 hB18.c821 hB48.c2171 c3152 hB3.c154 c3143 hB61.c2771
  have c3156 := r3156 P hD3.c3037 hD2.c3000 c3140 hB0.c15 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2606 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB57.c2607 hB33.c1499 hB0.c20 hB51.c2303 hB51.c2298 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB18.c838 hB51.c2305 c3142 hB2.c92 hB49.c2248
  have c3157 := r3157 P hB0.c19 hB0.c41 hB0.c42 hB1.c46 hB49.c2249 c3141 c3143
  have c3158 := r3158 P hD2.c2999 hD3.c3005 hD2.c3003 c3140 hD5.c3113 hB0.c13 hB0.c11 hB0.c8 hB57.c2604 hB0.c20 hB0.c23 hB0.c6 hB50.c2276 hB50.c2269 hB0.c19 hB0.c41 hB0.c43 hB50.c2256 hB49.c2211 hD5.c3105 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB57.c2605 hB33.c1497 hB23.c1078 hB0.c15 hB33.c1492 hB17.c776 hB25.c1132 hD5.c3106 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB24.c1097 hB35.c1619 hB35.c1583 hB25.c1139 hB25.c1128 hB35.c1599 hB37.c1668 hB36.c1642 hB36.c1637 hB55.c2516 hB59.c2662 hB63.c2839 c3153 hB8.c371 c3144 hB24.c1102 hB56.c2524 hB56.c2527 hB12.c557 hB2.c123 hB24.c1124
  have c3159 := r3159 P hD2.c2999 hD3.c3005 hD2.c3003 hD5.c3106 hD5.c3105 hB0.c3 hB0.c1 hB52.c2362 hB52.c2359 hB0.c20 hB0.c23 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB0.c19 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB49.c2206 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB24.c1097 hB35.c1619 hB35.c1583 hB25.c1139 hB25.c1128 hB35.c1599 hB37.c1668 hB36.c1642 hB25.c1132 hD5.c3113 hB17.c776 hB33.c1492 c3140 hB0.c13 hB0.c15 hB23.c1078 hB33.c1497 hB57.c2605 hB0.c6 hB0.c11 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB33.c1500 hB50.c2256 hB50.c2269 hB50.c2276 hB0.c8 hB52.c2383 hB53.c2391 hB52.c2385 hB53.c2393 hB57.c2604 c3151 hB56.c2543 hB63.c2847 hB56.c2544 c3155 c3156 c3157 c3158 hB1.c61 hB35.c1614 hB55.c2515 hB59.c2671 hB63.c2838 c3154 hB8.c371 c3144 hB24.c1102 hB56.c2524 hB56.c2527 hB12.c557 hB2.c123 hB24.c1124
  have c3160 := r3160 P hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD2.c2999 hD1.c2943 hD3.c3005 hD3.c3037 hB0.c20 hB0.c22 hB0.c28 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB33.c1492 hB35.c1583 hB35.c1581 hB17.c776 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hB17.c768 hB8.c377 hB8.c392 hB35.c1599 hB8.c395 hB36.c1642 hB8.c386 hB35.c1619 hB8.c374 hB37.c1668 hB8.c380 hB8.c401 hB8.c389 hB8.c383 hD5.c3105 hB59.c2671 hB8.c371 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hD4.c3064 hB51.c2303 hB51.c2298 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB51.c2312 hB51.c2337 hB33.c1498 hB57.c2607 hB57.c2606 hB55.c2515 hB63.c2838 c3144 hB26.c1189 hB56.c2525 hB2.c92
  have c3161 := r3161 P hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c2999 hD1.c2943 hB0.c20 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hB17.c768 hB33.c1492 hB17.c776 hD5.c3105 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB26.c1197 hB25.c1158 hB35.c1619 hB35.c1583 hB26.c1178 hB27.c1222 hB26.c1211 hB35.c1599 hB37.c1668 hB36.c1642 hB59.c2671 hB8.c371 hB16.c760 hB26.c1202 c3160 hB0.c15 hB0.c17 hB25.c1144 hB26.c1183 hB55.c2506 hB11.c526
  have c3162 := r3162 P hB0.c10 hB0.c11 hB0.c15 hD5.c3135 hB42.c1906
  have c3163 := r3163 P hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB25.c1156 hB1.c57 hB26.c1197 hB25.c1158 hB26.c1178 hB27.c1222 hB26.c1211 hB0.c17 hB25.c1144 hB26.c1183 hB55.c2506 hB11.c526
  have c3164 := r3164 P hD2.c3002 hD2.c3001 hD3.c3008 hD3.c3012 hD3.c3011 hD3.c3005 hD2.c2999 hD1.c2943 hD2.c3000 hD2.c3003 hB0.c20 hB0.c22 hB0.c28 hB10.c494 hB30.c1352 hB10.c470 hB10.c488 hB56.c2547 hB0.c27 hB0.c35 hB0.c23 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c417 hB34.c1542 hB33.c1505 hB9.c432 hB56.c2546 hB9.c423 hB33.c1519 hB9.c408 hB33.c1503 hB9.c414 hB9.c420 hB8.c405 hB34.c1565 hB9.c411 hB9.c426 hB28.c1275 hB34.c1531 hB28.c1274 hB8.c402 hB32.c1444 hD5.c3136 hB10.c482 hB28.c1271 hB10.c479 hB10.c485 hB10.c471 hB10.c467 hB10.c465 hB10.c473 hB30.c1390 hB56.c2545 hB10.c476 hB10.c463 hB10.c454 hB10.c451 hB9.c448 hB31.c1434 hB32.c1458 hB31.c1440 hB31.c1438 hB9.c439 hB16.c765 hB9.c445 hB9.c436 hB9.c434 hB9.c442 hB9.c440 hB28.c1273 hB10.c457 hB9.c433 hB57.c2580 hB10.c464 hD4.c3064 hB17.c768 hB33.c1492 hB17.c776 hD5.c3106 hD5.c3105 hB0.c3 hB0.c1 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 hB0.c43 hB59.c2671 c3161 hB8.c371 hB26.c1205 hB49.c2248 hB16.c760 c3163 hB0.c13 hB0.c15 hB33.c1497 hB57.c2605 hB57.c2604 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB55.c2515 hB63.c2838 hB50.c2256 hB50.c2269 hB50.c2276 c3144 hB56.c2524 hB56.c2527 hB2.c123
  have c3165 := r3165 P hD2.c3003 hD5.c3106 hB0.c20 hB0.c23 hD5.c3105 hB0.c3 hB0.c1 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB56.c2524 hB56.c2527 hB2.c123
  have c3166 := r3166 P hD5.c3106 hB0.c20 hB0.c23 hD5.c3105 hB0.c3 hB0.c1 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB49.c2206 hB18.c832 hB49.c2232 hB2.c123
  have c3167 := r3167 P hD2.c3000 hB49.c2248 c3166 hD5.c3105 hB0.c3 hB0.c1 hB52.c2362 hB52.c2359 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB0.c19 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB36.c1664 c3165 hB1.c61 hB55.c2516 hB63.c2839 c3144
  have c3168 := r3168 P hD3.c3005 hD2.c3000 hD2.c2999 hB49.c2248 hB33.c1500 hD5.c3105 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB53.c2391 hB52.c2383 hB33.c1492 hB17.c776 hD5.c3106 hB52.c2362 hB52.c2359 hB0.c20 hB0.c23 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB53.c2388 hB53.c2386 hB52.c2353 hB52.c2351 hB0.c19 hB52.c2380 hB52.c2378 hB52.c2371 hB52.c2368 hB49.c2206 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c43 hB1.c46 hB1.c51 hB12.c563 hB13.c587 hB12.c584 hB12.c581 hB12.c578 hB12.c575 hB12.c572 hB12.c569 hB12.c566 hB12.c560 hB24.c1112 hB24.c1086 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB24.c1097 hB35.c1619 hB35.c1583 hB25.c1139 hB25.c1128 hB35.c1599 hB37.c1668 hB36.c1642 hB0.c13 hB23.c1078 hB33.c1497 hB57.c2605 hB57.c2604 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2211 hB50.c2256 hB50.c2269 hB50.c2276 c3166 c3167 hB8.c371 hB36.c1637 hB1.c61 hB49.c2233 hB54.c2475 hB2.c123 hB55.c2485 hB55.c2481 hB12.c557
  have c3169 := r3169 P hD3.c3009 hD3.c3005 hB37.c1698 hB37.c1686 hB0.c17 hB37.c1679 hB37.c1683 hB37.c1709 hB38.c1720 hB38.c1732 hB37.c1704 hB38.c1712 hB38.c1717 hB38.c1718 hB38.c1724 hB38.c1729 hB38.c1730 hB37.c1695 hB37.c1693 hB7.c340
  have c3170 := r3170 P hD3.c3037 hD5.c3105 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hD5.c3106 hB0.c20 hB51.c2303 hB51.c2298 hB0.c23 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB0.c19 hB0.c41 hB51.c2328 hB51.c2316 hB52.c2344 hB50.c2290 hB50.c2285 hB49.c2206 hB51.c2312 hB51.c2337 hB0.c42 hB0.c45 hB1.c51 hB49.c2233 hB51.c2306 hB2.c123 hB2.c92 hB18.c831
  exact ⟨c3139, c3140, c3141, c3142, c3143, c3144, c3145, c3146, c3147, c3148, c3149, c3150, c3151, c3152, c3153, c3154, c3155, c3156, c3157, c3158, c3159, c3160, c3161, c3162, c3163, c3164, c3165, c3166, c3167, c3168, c3169, c3170⟩
end E827Upper.Ordinary.RUP
