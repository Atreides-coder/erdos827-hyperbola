module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3005 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c39 : C39 P)
    : C3005 P := by
  intro arg0
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c39 u0 arg0

private theorem r3006 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c1247 : C1247 P)
    : C3006 P := by
  intro arg0
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1247 arg0 u1 u0

private theorem r3007 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c1266 : C1266 P)
    : C3007 P := by
  intro arg0
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  exact c1266 arg0 u1 u0

private theorem r3008 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c54 : C54 P)
    : C3008 P := by
  intro arg0
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c54 u0 arg0

private theorem r3009 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c55 : C55 P)
    : C3009 P := by
  intro arg0
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c55 u0 arg0

private theorem r3010 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c905 : C905 P)
    : C3010 P := by
  intro arg0
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  exact c905 arg0 u1 u0

private theorem r3011 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c1355 : C1355 P)
    : C3011 P := by
  intro arg0
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1355 arg0 u0 u1

private theorem r3012 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c1369 : C1369 P)
    : C3012 P := by
  intro arg0
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c1369 arg0 u0 u1

private theorem r3014 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3000 : C3000 P)
    (c984 : C984 P)
    : C3014 P := by
  intro arg0
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c984 arg0 u0 u1

private theorem r3015 (P : Nat → Prop)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2122 : C2122 P)
    (c2120 : C2120 P)
    (c2070 : C2070 P)
    (c2064 : C2064 P)
    (c2107 : C2107 P)
    (c2104 : C2104 P)
    (c2088 : C2088 P)
    (c2084 : C2084 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c2129 : C2129 P)
    (c2779 : C2779 P)
    (c2075 : C2075 P)
    (c2095 : C2095 P)
    (c2081 : C2081 P)
    (c2113 : C2113 P)
    (c2100 : C2100 P)
    (c2117 : C2117 P)
    (c185 : C185 P)
    : C3015 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8 := fun opp => c17 opp arg3
  have u1 : ¬ P 6 := fun opp => c13 opp u0
  have u2 : ¬ P 3 := fun opp => c6 opp u1
  have u3 : ¬ P 121 := fun opp => c2122 opp arg1 u2
  have u4 : ¬ P 122 := fun opp => c2120 opp arg1 u2
  have u5 : ¬ P 133 := fun opp => c2070 opp arg1 u0
  have u6 : ¬ P 134 := fun opp => c2064 opp arg1 u0
  have u7 : ¬ P 125 := fun opp => c2107 opp arg1 u2
  have u8 : ¬ P 126 := fun opp => c2104 opp arg1 u2
  have u9 : ¬ P 129 := fun opp => c2088 opp arg1 u0
  have u10 : ¬ P 130 := fun opp => c2084 opp arg1 u0
  have u11 : ¬ P 2 := fun opp => c5 opp u2
  have u12 : ¬ P 1 := fun opp => c3 opp u11
  have u13 : ¬ P 115 := fun opp => c2143 opp u12 u0
  have u14 : ¬ P 119 := fun opp => c2127 opp u12 u0
  have u15 : ¬ P 116 := fun opp => c2141 opp u2 u0
  have u16 : ¬ P 120 := fun opp => c2125 opp u2 u0
  have u17 : ¬ P 118 := fun opp => c2129 opp arg0 arg3
  have u18 : ¬ P 14 := fun opp => c2779 arg0 opp u2 arg3
  have u19 : ¬ P 132 := fun opp => c2075 opp u0 u18
  have u20 : ¬ P 128 := fun opp => c2095 opp u0 u18
  have u21 : ¬ P 131 := fun opp => c2081 opp u2 u18
  have u22 : ¬ P 124 := fun opp => c2113 opp u2 u18
  have u23 : ¬ P 127 := fun opp => c2100 opp u12 u18
  have u24 : ¬ P 123 := fun opp => c2117 opp u12 u18
  exact c185 u13 u15 arg2 u17 u14 u16 u3 u4 u24 u22 u7 u8 u23 u20 u9 u10 u21 u19 u5 u6

private theorem r3016 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c3008 : C3008 P)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3000 : C3000 P)
    (c3001 : C3001 P)
    (c3014 : C3014 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c41 : C41 P)
    (c2960 : C2960 P)
    (c2195 : C2195 P)
    (c960 : C960 P)
    (c50 : C50 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c2739 : C2739 P)
    (c2976 : C2976 P)
    (c2137 : C2137 P)
    (c3015 : C3015 P)
    (c1011 : C1011 P)
    (c1004 : C1004 P)
    (c6 : C6 P)
    (c2569 : C2569 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c52 : C52 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c15 : C15 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c1 : C1 P)
    (c24 : C24 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c1373 : C1373 P)
    (c1385 : C1385 P)
    (c1359 : C1359 P)
    (c1366 : C1366 P)
    (c1367 : C1367 P)
    (c1394 : C1394 P)
    (c1407 : C1407 P)
    (c1416 : C1416 P)
    (c1425 : C1425 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c2963 : C2963 P)
    (c985 : C985 P)
    (c995 : C995 P)
    (c996 : C996 P)
    (c998 : C998 P)
    (c1002 : C1002 P)
    (c1003 : C1003 P)
    (c1005 : C1005 P)
    (c1009 : C1009 P)
    (c1010 : C1010 P)
    (c982 : C982 P)
    (c977 : C977 P)
    (c983 : C983 P)
    (c715 : C715 P)
    (c619 : C619 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c1352 : C1352 P)
    (c1390 : C1390 P)
    (c1412 : C1412 P)
    (c1430 : C1430 P)
    (c2970 : C2970 P)
    (c464 : C464 P)
    : C3016 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u4 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u5 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u6 : ¬ P 407 := fun opp => c3014 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u9 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u10 : ¬ P 311 := fun opp => c3011 opp
  have u11 : ¬ P 307 := fun opp => c3012 opp
  have u12 : ¬ P 20 := fun opp => c41 opp arg5
  have u13 : P 26 := Classical.byContradiction fun opp => c2960 opp arg1
  have u14 : ¬ P 97 := fun opp => c2195 opp u13 u12
  have u15 : ¬ P 414 := fun opp => c960 opp u13 u12
  have u16 : P 30 := Classical.byContradiction fun opp => c50 u13 opp
  have u17 : ¬ P 8 := fun opp => c17 opp arg7
  have u18 : ¬ P 6 := fun opp => c13 opp u17
  have u19 : ¬ P 162 := fun opp => c2739 opp arg3 u18 arg7
  have u20 : P 16 := Classical.byContradiction fun opp => c2976 arg1 opp u19 arg7
  have u21 : ¬ P 117 := fun opp => c2137 opp arg3 u12
  have u22 : ¬ P 98 := fun opp => c3015 opp arg2 u21 arg7
  have u23 : ¬ P 395 := fun opp => c1011 opp u4 arg2
  have u24 : ¬ P 399 := fun opp => c1004 opp u4 arg2
  have u25 : ¬ P 3 := fun opp => c6 opp u18
  have u26 : ¬ P 314 := fun opp => c2569 opp arg2 u25 arg7
  have u27 : ¬ P 403 := fun opp => c997 opp u2 arg2
  have u28 : ¬ P 411 := fun opp => c976 opp u2 arg2
  have u29 : ¬ P 412 := fun opp => c975 opp u7 arg2
  have u30 : P 31 := Classical.byContradiction fun opp => c52 arg3 opp
  have u31 : ¬ P 11 := fun opp => c21 opp arg5
  have u32 : ¬ P 10 := fun opp => c20 opp u31
  have u33 : ¬ P 7 := fun opp => c15 opp u17
  have u34 : ¬ P 2 := fun opp => c5 opp u25
  have u35 : ¬ P 1 := fun opp => c3 opp u34
  have u36 : ¬ P 95 := fun opp => c2199 opp u35 u33
  have u37 : ¬ P 99 := fun opp => c2191 opp u35 u33
  have u38 : ¬ P 0 := fun opp => c1 opp u35
  have u39 : ¬ P 12 := fun opp => c24 opp arg6
  have u40 : ¬ P 5 := fun opp => c11 opp u18
  have u41 : ¬ P 4 := fun opp => c8 opp u40
  have u42 : ¬ P 112 := fun opp => c2156 opp u33 arg0
  have u43 : ¬ P 108 := fun opp => c2172 opp u33 arg0
  have u44 : ¬ P 306 := fun opp => c1373 opp u8 arg0
  have u45 : ¬ P 305 := fun opp => c1385 opp u8 arg0
  have u46 : ¬ P 310 := fun opp => c1359 opp u9 arg0
  have u47 : ¬ P 309 := fun opp => c1366 opp u9 arg0
  have u48 : ¬ P 308 := fun opp => c1367 opp u9 arg0
  have u49 : ¬ P 302 := fun opp => c1394 opp u9 arg0
  have u50 : ¬ P 301 := fun opp => c1407 opp u9 arg0
  have u51 : ¬ P 298 := fun opp => c1416 opp u9 arg0
  have u52 : ¬ P 297 := fun opp => c1425 opp u9 arg0
  have u53 : ¬ P 111 := fun opp => c2159 opp u34 arg0
  have u54 : ¬ P 104 := fun opp => c2182 opp u34 arg0
  have u55 : ¬ P 107 := fun opp => c2173 opp u35 arg0
  have u56 : ¬ P 103 := fun opp => c2183 opp u35 arg0
  have u57 : ¬ P 23 := fun opp => c2963 opp u36 u37 u54 u53 u56 u55 u43 u42 u33 u34 arg4 u14 u22
  have u58 : ¬ P 406 := fun opp => c985 opp arg2 u57
  have u59 : ¬ P 405 := fun opp => c995 opp arg2 u57
  have u60 : ¬ P 404 := fun opp => c996 opp arg2 u57
  have u61 : ¬ P 402 := fun opp => c998 opp arg2 u57
  have u62 : ¬ P 401 := fun opp => c1002 opp arg2 u57
  have u63 : ¬ P 400 := fun opp => c1003 opp arg2 u57
  have u64 : ¬ P 398 := fun opp => c1005 opp arg2 u57
  have u65 : ¬ P 397 := fun opp => c1009 opp arg2 u57
  have u66 : ¬ P 396 := fun opp => c1010 opp arg2 u57
  have u67 : ¬ P 409 := fun opp => c982 opp u4 u57
  have u68 : ¬ P 410 := fun opp => c977 opp u4 u57
  have u69 : ¬ P 408 := fun opp => c983 opp u4 u57
  have u70 : P 14 := Classical.byContradiction fun opp => c715 u38 u35 u34 u25 u41 u40 u18 u33 u17 arg7 u32 u31 u39 arg0 opp u9 u20 arg1 u5 u8 u12 arg5 arg6 u57 arg2 u4 u13 arg3 u3 u2 u16 u30 u1 u7 u0
  have u71 : P 413 := Classical.byContradiction fun opp => c619 u23 u66 u65 u64 u24 u63 u62 u61 u27 u60 u59 u58 u6 u69 u67 u68 u28 u29 opp u15
  have u72 : ¬ P 304 := fun opp => c1388 opp u70 arg0
  have u73 : ¬ P 300 := fun opp => c1410 opp u70 arg0
  have u74 : ¬ P 296 := fun opp => c1427 opp u70 arg0
  have u75 : ¬ P 312 := fun opp => c1352 opp u7 u70
  have u76 : ¬ P 303 := fun opp => c1390 opp u8 u70
  have u77 : ¬ P 299 := fun opp => c1412 opp u9 u70
  have u78 : ¬ P 295 := fun opp => c1430 opp u9 u70
  have u79 : ¬ P 313 := fun opp => c2970 opp u71
  exact c464 u78 u74 u52 u51 u77 u73 u50 u49 u76 u72 u45 u44 u11 u48 u47 u46 u10 u75 u79 u26

private theorem r3017 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2943 : C2943 P)
    (c3008 : C3008 P)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3000 : C3000 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c2739 : C2739 P)
    (c52 : C52 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c41 : C41 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c24 : C24 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c15 : C15 P)
    (c2960 : C2960 P)
    (c2976 : C2976 P)
    (c50 : C50 P)
    (c3016 : C3016 P)
    (c26 : C26 P)
    (c28 : C28 P)
    (c716 : C716 P)
    : C3017 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u6 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u7 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : ¬ P 8 := fun opp => c17 opp arg6
  have u10 : ¬ P 6 := fun opp => c13 opp u9
  have u11 : ¬ P 162 := fun opp => c2739 opp arg2 u10 arg6
  have u12 : P 31 := Classical.byContradiction fun opp => c52 arg2 opp
  have u13 : ¬ P 11 := fun opp => c21 opp arg4
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 20 := fun opp => c41 opp arg4
  have u16 : ¬ P 3 := fun opp => c6 opp u10
  have u17 : ¬ P 2 := fun opp => c5 opp u16
  have u18 : ¬ P 1 := fun opp => c3 opp u17
  have u19 : ¬ P 0 := fun opp => c1 opp u18
  have u20 : ¬ P 12 := fun opp => c24 opp arg5
  have u21 : ¬ P 5 := fun opp => c11 opp u10
  have u22 : ¬ P 4 := fun opp => c8 opp u21
  have u23 : ¬ P 7 := fun opp => c15 opp u9
  have u24 : P 26 := Classical.byContradiction fun opp => c2960 opp arg0
  have u25 : P 16 := Classical.byContradiction fun opp => c2976 arg0 opp u11 arg6
  have u26 : P 30 := Classical.byContradiction fun opp => c50 u24 opp
  have u27 : P 13 := Classical.byContradiction fun opp => c3016 opp arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u28 : P 23 := Classical.byContradiction fun opp => c26 u27 opp
  have u29 : P 14 := Classical.byContradiction fun opp => c28 u27 opp
  exact c716 u19 u18 u17 u16 u22 u21 u10 u23 u9 arg6 u14 u13 u20 u27 u29 u8 u25 arg0 u7 u6 u15 arg4 arg5 u28 arg1 u5 u24 arg2 u4 u3 u26 u12 u2 u1 u0

private theorem r3018 (P : Nat → Prop)
    (c52 : C52 P)
    (c1903 : C1903 P)
    (c41 : C41 P)
    (c2137 : C2137 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c1886 : C1886 P)
    (c1882 : C1882 P)
    (c1865 : C1865 P)
    (c1861 : C1861 P)
    (c1846 : C1846 P)
    (c1841 : C1841 P)
    (c1826 : C1826 P)
    (c1816 : C1816 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c2084 : C2084 P)
    (c2088 : C2088 P)
    (c2104 : C2104 P)
    (c2107 : C2107 P)
    (c2064 : C2064 P)
    (c2070 : C2070 P)
    (c2120 : C2120 P)
    (c2122 : C2122 P)
    (c3017 : C3017 P)
    (c30 : C30 P)
    (c2927 : C2927 P)
    (c2075 : C2075 P)
    (c2095 : C2095 P)
    (c2081 : C2081 P)
    (c2113 : C2113 P)
    (c2100 : C2100 P)
    (c2117 : C2117 P)
    (c1895 : C1895 P)
    (c185 : C185 P)
    : C3018 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 31 := Classical.byContradiction fun opp => c52 arg1 opp
  have u1 : ¬ P 177 := fun opp => c1903 opp u0 arg4
  have u2 : ¬ P 20 := fun opp => c41 opp arg3
  have u3 : ¬ P 117 := fun opp => c2137 opp arg1 u2
  have u4 : ¬ P 8 := fun opp => c17 opp arg5
  have u5 : ¬ P 6 := fun opp => c13 opp u4
  have u6 : ¬ P 181 := fun opp => c1886 opp arg1 u5
  have u7 : ¬ P 182 := fun opp => c1882 opp arg1 u5
  have u8 : ¬ P 185 := fun opp => c1865 opp arg1 u5
  have u9 : ¬ P 186 := fun opp => c1861 opp arg1 u5
  have u10 : ¬ P 189 := fun opp => c1846 opp arg1 u4
  have u11 : ¬ P 190 := fun opp => c1841 opp arg1 u4
  have u12 : ¬ P 193 := fun opp => c1826 opp arg1 u4
  have u13 : ¬ P 194 := fun opp => c1816 opp arg1 u4
  have u14 : ¬ P 11 := fun opp => c21 opp arg3
  have u15 : ¬ P 10 := fun opp => c20 opp u14
  have u16 : ¬ P 3 := fun opp => c6 opp u5
  have u17 : ¬ P 2 := fun opp => c5 opp u16
  have u18 : ¬ P 1 := fun opp => c3 opp u17
  have u19 : ¬ P 115 := fun opp => c2143 opp u18 u4
  have u20 : ¬ P 119 := fun opp => c2127 opp u18 u4
  have u21 : ¬ P 5 := fun opp => c11 opp u5
  have u22 : ¬ P 4 := fun opp => c8 opp u21
  have u23 : ¬ P 116 := fun opp => c2141 opp u16 u4
  have u24 : ¬ P 120 := fun opp => c2125 opp u16 u4
  have u25 : ¬ P 130 := fun opp => c2084 opp arg0 u4
  have u26 : ¬ P 129 := fun opp => c2088 opp arg0 u4
  have u27 : ¬ P 126 := fun opp => c2104 opp arg0 u16
  have u28 : ¬ P 125 := fun opp => c2107 opp arg0 u16
  have u29 : ¬ P 134 := fun opp => c2064 opp arg0 u4
  have u30 : ¬ P 133 := fun opp => c2070 opp arg0 u4
  have u31 : ¬ P 122 := fun opp => c2120 opp arg0 u16
  have u32 : ¬ P 121 := fun opp => c2122 opp arg0 u16
  have u33 : ¬ P 17 := fun opp => c3017 opp arg0 arg1 arg2 arg3 arg4 arg5
  have u34 : ¬ P 14 := fun opp => c30 opp u33
  have u35 : P 178 := Classical.byContradiction fun opp => c2927 u33 u10 u11 u12 u13 u4 u1 opp u6 u7 u8 u9 u5 u22
  have u36 : ¬ P 132 := fun opp => c2075 opp u4 u34
  have u37 : ¬ P 128 := fun opp => c2095 opp u4 u34
  have u38 : ¬ P 131 := fun opp => c2081 opp u16 u34
  have u39 : ¬ P 124 := fun opp => c2113 opp u16 u34
  have u40 : ¬ P 127 := fun opp => c2100 opp u18 u34
  have u41 : ¬ P 123 := fun opp => c2117 opp u18 u34
  have u42 : ¬ P 118 := fun opp => c1895 u35 opp u15
  exact c185 u19 u23 u3 u42 u20 u24 u32 u31 u41 u39 u28 u27 u40 u37 u26 u25 u38 u36 u30 u29

private theorem r3019 (P : Nat → Prop)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c2927 : C2927 P)
    (c1549 : C1549 P)
    (c1558 : C1558 P)
    (c2932 : C2932 P)
    : C3019 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u0 : ¬ P 6 := fun opp => c13 opp arg12
  have u1 : ¬ P 5 := fun opp => c11 opp u0
  have u2 : ¬ P 4 := fun opp => c8 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u0
  have u4 : P 178 := Classical.byContradiction fun opp => c2927 arg0 arg6 arg7 arg8 arg9 arg12 arg1 opp arg2 arg3 arg4 arg5 u0 u2
  have u5 : ¬ P 258 := fun opp => c1549 opp u4 u3
  have u6 : ¬ P 257 := fun opp => c1558 opp u4 u3
  exact c2932 arg0 u5 arg11 u6 arg10

private theorem r3020 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3001 : C3001 P)
    (c3000 : C3000 P)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3008 : C3008 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c41 : C41 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c24 : C24 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c15 : C15 P)
    (c52 : C52 P)
    (c2739 : C2739 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c1903 : C1903 P)
    (c3018 : C3018 P)
    (c29 : C29 P)
    (c46 : C46 P)
    (c28 : C28 P)
    (c3019 : C3019 P)
    (c2960 : C2960 P)
    (c2976 : C2976 P)
    (c50 : C50 P)
    (c2965 : C2965 P)
    : C3020 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u5 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u6 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u7 : ¬ P 11 := fun opp => c21 opp arg2
  have u8 : ¬ P 10 := fun opp => c20 opp u7
  have u9 : ¬ P 20 := fun opp => c41 opp arg2
  have u10 : ¬ P 8 := fun opp => c17 opp arg4
  have u11 : ¬ P 6 := fun opp => c13 opp u10
  have u12 : ¬ P 3 := fun opp => c6 opp u11
  have u13 : ¬ P 2 := fun opp => c5 opp u12
  have u14 : ¬ P 1 := fun opp => c3 opp u13
  have u15 : ¬ P 0 := fun opp => c1 opp u14
  have u16 : ¬ P 12 := fun opp => c24 opp arg3
  have u17 : ¬ P 5 := fun opp => c11 opp u11
  have u18 : ¬ P 4 := fun opp => c8 opp u17
  have u19 : ¬ P 7 := fun opp => c15 opp u10
  have u20 : P 31 := Classical.byContradiction fun opp => c52 arg0 opp
  have u21 : ¬ P 162 := fun opp => c2739 opp arg0 u11 arg4
  have u22 : ¬ P 194 := fun opp => c1816 opp arg0 u10
  have u23 : ¬ P 193 := fun opp => c1826 opp arg0 u10
  have u24 : ¬ P 190 := fun opp => c1841 opp arg0 u10
  have u25 : ¬ P 189 := fun opp => c1846 opp arg0 u10
  have u26 : ¬ P 186 := fun opp => c1861 opp arg0 u11
  have u27 : ¬ P 185 := fun opp => c1865 opp arg0 u11
  have u28 : ¬ P 182 := fun opp => c1882 opp arg0 u11
  have u29 : ¬ P 181 := fun opp => c1886 opp arg0 u11
  have u30 : ¬ P 177 := fun opp => c1903 opp u20 arg3
  have u31 : ¬ P 24 := fun opp => c3018 opp arg0 arg1 arg2 arg3 arg4
  have u32 : ¬ P 14 := fun opp => c29 opp u31
  have u33 : ¬ P 23 := fun opp => c46 opp u31
  have u34 : ¬ P 13 := fun opp => c28 opp u32
  have u35 : P 17 := Classical.byContradiction fun opp => c3019 opp u30 u29 u28 u27 u26 u25 u24 u23 u22 u20 u8 u10
  have u36 : P 26 := Classical.byContradiction fun opp => c2960 opp u35
  have u37 : P 16 := Classical.byContradiction fun opp => c2976 u35 opp u21 arg4
  have u38 : P 30 := Classical.byContradiction fun opp => c50 u36 opp
  exact c2965 u11 u31 u15 u14 u13 u33 u18 u17 u6 u19 u8 u7 u16 u34 u32 u10 u12 u35 u2 u5 u4 arg2 arg3 u9 u37 u3 u36 arg0 u1 u0 u38 u20

private theorem r3021 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c783 : C783 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c15 : C15 P)
    (c6 : C6 P)
    (c1484 : C1484 P)
    (c5 : C5 P)
    (c2812 : C2812 P)
    (c2325 : C2325 P)
    (c24 : C24 P)
    (c21 : C21 P)
    (c41 : C41 P)
    (c20 : C20 P)
    (c2185 : C2185 P)
    (c3020 : C3020 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c35 : C35 P)
    (c1504 : C1504 P)
    (c1518 : C1518 P)
    (c1506 : C1506 P)
    (c1530 : C1530 P)
    (c1520 : C1520 P)
    (c1532 : C1532 P)
    (c28 : C28 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c1604 : C1604 P)
    (c1625 : C1625 P)
    (c2949 : C2949 P)
    (c2951 : C2951 P)
    (c425 : C425 P)
    (c431 : C431 P)
    (c413 : C413 P)
    (c419 : C419 P)
    (c2895 : C2895 P)
    (c2920 : C2920 P)
    (c1544 : C1544 P)
    : C3021 P := by
  intro arg0 arg1
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : ¬ P 250 := fun opp => c783 opp arg1
  have u4 : ¬ P 8 := fun opp => c17 opp arg0
  have u5 : ¬ P 6 := fun opp => c13 opp u4
  have u6 : ¬ P 7 := fun opp => c15 opp u4
  have u7 : ¬ P 3 := fun opp => c6 opp u5
  have u8 : ¬ P 274 := fun opp => c1484 opp arg1 u6
  have u9 : ¬ P 2 := fun opp => c5 opp u7
  have u10 : ¬ P 22 := fun opp => c2812 arg1 opp u7 arg0
  have u11 : ¬ P 21 := fun opp => c2325 arg1 opp u9
  have u12 : ¬ P 12 := fun opp => c24 opp u10
  have u13 : ¬ P 11 := fun opp => c21 opp u11
  have u14 : ¬ P 20 := fun opp => c41 opp u11
  have u15 : ¬ P 10 := fun opp => c20 opp u13
  have u16 : ¬ P 102 := fun opp => c2185 opp arg1 u14
  have u17 : ¬ P 27 := fun opp => c3020 opp u16 u11 u10 arg0
  have u18 : ¬ P 17 := fun opp => c36 opp u17
  have u19 : ¬ P 14 := fun opp => c30 opp u18
  have u20 : ¬ P 16 := fun opp => c35 opp u18
  have u21 : ¬ P 272 := fun opp => c1504 opp u19 u18
  have u22 : ¬ P 268 := fun opp => c1518 opp u19 u18
  have u23 : ¬ P 271 := fun opp => c1506 opp u12 u18
  have u24 : ¬ P 264 := fun opp => c1530 opp u12 u18
  have u25 : ¬ P 267 := fun opp => c1520 opp u15 u18
  have u26 : ¬ P 263 := fun opp => c1532 opp u15 u18
  have u27 : ¬ P 13 := fun opp => c28 opp u19
  have u28 : ¬ P 252 := fun opp => c1582 opp u27 u20
  have u29 : ¬ P 248 := fun opp => c1598 opp u27 u20
  have u30 : ¬ P 247 := fun opp => c1600 opp u15 u20
  have u31 : ¬ P 243 := fun opp => c1620 opp u15 u20
  have u32 : ¬ P 251 := fun opp => c1584 opp u13 u20
  have u33 : ¬ P 244 := fun opp => c1618 opp u13 u20
  have u34 : ¬ P 246 := fun opp => c1604 opp arg1 u20
  have u35 : ¬ P 242 := fun opp => c1625 opp arg1 u27
  have u36 : ¬ P 257 := fun opp => c2949 opp u31 u30 u33 u32 u35 u34 u3 u13 u29 u28 u27 u0
  have u37 : ¬ P 31 := fun opp => c2951 u17 u36 u15 opp
  have u38 : ¬ P 269 := fun opp => c425 opp u15 u12 u19 u18 u37
  have u39 : ¬ P 273 := fun opp => c431 opp u15 u12 u19 u18 u37
  have u40 : ¬ P 261 := fun opp => c413 opp u15 u12 u19 u18 u37
  have u41 : ¬ P 265 := fun opp => c419 opp u15 u12 u19 u18 u37
  have u42 : P 238 := Classical.byContradiction fun opp => c2895 arg1 opp u37
  have u43 : P 258 := Classical.byContradiction fun opp => c2920 arg1 u8 opp u1 u39 u38 u41 u40 u36 u26 u25 u24 u23 u22 u21 u20 u19
  exact c1544 u43 u42 u2

private theorem r3022 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c783 : C783 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c35 : C35 P)
    (c1504 : C1504 P)
    (c1518 : C1518 P)
    (c16 : C16 P)
    (c25 : C25 P)
    (c28 : C28 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c1604 : C1604 P)
    (c15 : C15 P)
    (c23 : C23 P)
    (c1506 : C1506 P)
    (c1530 : C1530 P)
    (c1625 : C1625 P)
    (c1484 : C1484 P)
    (c20 : C20 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c1520 : C1520 P)
    (c1532 : C1532 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c2949 : C2949 P)
    (c2951 : C2951 P)
    (c425 : C425 P)
    (c431 : C431 P)
    (c413 : C413 P)
    (c419 : C419 P)
    (c2895 : C2895 P)
    (c2920 : C2920 P)
    (c1544 : C1544 P)
    : C3022 P := by
  intro arg0 arg1
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : ¬ P 250 := fun opp => c783 opp arg1
  have u4 : ¬ P 17 := fun opp => c36 opp arg0
  have u5 : ¬ P 14 := fun opp => c30 opp u4
  have u6 : ¬ P 16 := fun opp => c35 opp u4
  have u7 : ¬ P 272 := fun opp => c1504 opp u5 u4
  have u8 : ¬ P 268 := fun opp => c1518 opp u5 u4
  have u9 : ¬ P 8 := fun opp => c16 opp u5
  have u10 : ¬ P 12 := fun opp => c25 opp u5
  have u11 : ¬ P 13 := fun opp => c28 opp u5
  have u12 : ¬ P 252 := fun opp => c1582 opp u11 u6
  have u13 : ¬ P 248 := fun opp => c1598 opp u11 u6
  have u14 : ¬ P 246 := fun opp => c1604 opp arg1 u6
  have u15 : ¬ P 7 := fun opp => c15 opp u9
  have u16 : ¬ P 11 := fun opp => c23 opp u10
  have u17 : ¬ P 271 := fun opp => c1506 opp u10 u4
  have u18 : ¬ P 264 := fun opp => c1530 opp u10 u4
  have u19 : ¬ P 242 := fun opp => c1625 opp arg1 u11
  have u20 : ¬ P 274 := fun opp => c1484 opp arg1 u15
  have u21 : ¬ P 10 := fun opp => c20 opp u16
  have u22 : ¬ P 251 := fun opp => c1584 opp u16 u6
  have u23 : ¬ P 244 := fun opp => c1618 opp u16 u6
  have u24 : ¬ P 267 := fun opp => c1520 opp u21 u4
  have u25 : ¬ P 263 := fun opp => c1532 opp u21 u4
  have u26 : ¬ P 247 := fun opp => c1600 opp u21 u6
  have u27 : ¬ P 243 := fun opp => c1620 opp u21 u6
  have u28 : ¬ P 257 := fun opp => c2949 opp u27 u26 u23 u22 u19 u14 u3 u16 u13 u12 u11 u0
  have u29 : ¬ P 31 := fun opp => c2951 arg0 u28 u21 opp
  have u30 : ¬ P 269 := fun opp => c425 opp u21 u10 u5 u4 u29
  have u31 : ¬ P 273 := fun opp => c431 opp u21 u10 u5 u4 u29
  have u32 : ¬ P 261 := fun opp => c413 opp u21 u10 u5 u4 u29
  have u33 : ¬ P 265 := fun opp => c419 opp u21 u10 u5 u4 u29
  have u34 : P 238 := Classical.byContradiction fun opp => c2895 arg1 opp u29
  have u35 : P 258 := Classical.byContradiction fun opp => c2920 arg1 u20 opp u1 u31 u30 u33 u32 u28 u25 u24 u18 u17 u8 u7 u6 u5
  exact c1544 u35 u34 u2

private theorem r3023 (P : Nat → Prop)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c30 : C30 P)
    (c3019 : C3019 P)
    (c2075 : C2075 P)
    (c2095 : C2095 P)
    (c2081 : C2081 P)
    (c2113 : C2113 P)
    (c2100 : C2100 P)
    (c2117 : C2117 P)
    (c1902 : C1902 P)
    (c1903 : C1903 P)
    (c44 : C44 P)
    (c2084 : C2084 P)
    (c2104 : C2104 P)
    (c2120 : C2120 P)
    (c2954 : C2954 P)
    : C3023 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u0 : ¬ P 6 := fun opp => c13 opp arg11
  have u1 : ¬ P 3 := fun opp => c6 opp u0
  have u2 : ¬ P 2 := fun opp => c5 opp u1
  have u3 : ¬ P 1 := fun opp => c3 opp u2
  have u4 : ¬ P 115 := fun opp => c2143 opp u3 arg11
  have u5 : ¬ P 119 := fun opp => c2127 opp u3 arg11
  have u6 : ¬ P 14 := fun opp => c30 opp arg0
  have u7 : P 177 := Classical.byContradiction fun opp => c3019 arg0 opp arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg12 arg2 arg11
  have u8 : ¬ P 132 := fun opp => c2075 opp arg11 u6
  have u9 : ¬ P 128 := fun opp => c2095 opp arg11 u6
  have u10 : ¬ P 131 := fun opp => c2081 opp u1 u6
  have u11 : ¬ P 124 := fun opp => c2113 opp u1 u6
  have u12 : ¬ P 127 := fun opp => c2100 opp u3 u6
  have u13 : ¬ P 123 := fun opp => c2117 opp u3 u6
  have u14 : ¬ P 118 := fun opp => c1902 u7 opp arg2
  have u15 : P 22 := Classical.byContradiction fun opp => c1903 u7 arg12 opp
  have u16 : P 24 := Classical.byContradiction fun opp => c44 u15 opp
  have u17 : ¬ P 130 := fun opp => c2084 opp u16 arg11
  have u18 : ¬ P 126 := fun opp => c2104 opp u16 u1
  have u19 : ¬ P 122 := fun opp => c2120 opp u16 u1
  exact c2954 u16 u4 u5 u19 u11 u10 u13 u12 u18 u9 u8 arg11 arg1 u1 u14 u17

private theorem r3024 (P : Nat → Prop)
    (c3008 : C3008 P)
    (c3003 : C3003 P)
    (c3000 : C3000 P)
    (c3004 : C3004 P)
    (c1034 : C1034 P)
    (c1029 : C1029 P)
    (c1033 : C1033 P)
    (c1023 : C1023 P)
    (c1026 : C1026 P)
    (c1047 : C1047 P)
    (c1059 : C1059 P)
    (c1069 : C1069 P)
    (c1039 : C1039 P)
    (c1044 : C1044 P)
    (c1045 : C1045 P)
    (c1050 : C1050 P)
    (c1056 : C1056 P)
    (c1057 : C1057 P)
    (c1061 : C1061 P)
    (c1066 : C1066 P)
    (c1067 : C1067 P)
    (c588 : C588 P)
    : C3024 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u3 : ¬ P 387 := fun opp => c3004 opp
  have u4 : ¬ P 388 := fun opp => c1034 opp u2 arg3
  have u5 : ¬ P 390 := fun opp => c1029 opp u2 arg3
  have u6 : ¬ P 389 := fun opp => c1033 opp u2 arg3
  have u7 : ¬ P 392 := fun opp => c1023 opp u0 arg0
  have u8 : ¬ P 391 := fun opp => c1026 opp u1 arg0
  have u9 : ¬ P 383 := fun opp => c1047 opp u1 arg0
  have u10 : ¬ P 379 := fun opp => c1059 opp u2 arg0
  have u11 : ¬ P 375 := fun opp => c1069 opp u2 arg0
  have u12 : ¬ P 386 := fun opp => c1039 opp arg0 arg3
  have u13 : ¬ P 385 := fun opp => c1044 opp arg0 arg3
  have u14 : ¬ P 384 := fun opp => c1045 opp arg0 arg3
  have u15 : ¬ P 382 := fun opp => c1050 opp arg0 arg3
  have u16 : ¬ P 381 := fun opp => c1056 opp arg0 arg3
  have u17 : ¬ P 380 := fun opp => c1057 opp arg0 arg3
  have u18 : ¬ P 378 := fun opp => c1061 opp arg0 arg3
  have u19 : ¬ P 377 := fun opp => c1066 opp arg0 arg3
  have u20 : ¬ P 376 := fun opp => c1067 opp arg0 arg3
  exact c588 u11 u20 u19 u18 u10 u17 u16 u15 u9 u14 u13 u12 u3 u4 u6 u5 u8 u7 arg1 arg2

private theorem r3025 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3000 : C3000 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c28 : C28 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c15 : C15 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c2117 : C2117 P)
    (c2100 : C2100 P)
    (c2113 : C2113 P)
    (c2081 : C2081 P)
    (c2435 : C2435 P)
    (c2095 : C2095 P)
    (c2075 : C2075 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c2084 : C2084 P)
    (c2104 : C2104 P)
    (c2120 : C2120 P)
    (c2954 : C2954 P)
    (c2128 : C2128 P)
    (c2963 : C2963 P)
    (c982 : C982 P)
    (c2964 : C2964 P)
    : C3025 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u2 : ¬ P 6 := fun opp => c13 opp arg6
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : ¬ P 2 := fun opp => c5 opp u3
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 13 := fun opp => c28 opp arg1
  have u7 : ¬ P 103 := fun opp => c2183 opp u5 u6
  have u8 : ¬ P 107 := fun opp => c2173 opp u5 u6
  have u9 : ¬ P 104 := fun opp => c2182 opp u4 u6
  have u10 : ¬ P 111 := fun opp => c2159 opp u4 u6
  have u11 : ¬ P 7 := fun opp => c15 opp arg6
  have u12 : ¬ P 108 := fun opp => c2172 opp u11 u6
  have u13 : ¬ P 112 := fun opp => c2156 opp u11 u6
  have u14 : ¬ P 123 := fun opp => c2117 opp u5 arg1
  have u15 : ¬ P 127 := fun opp => c2100 opp u5 arg1
  have u16 : ¬ P 124 := fun opp => c2113 opp u3 arg1
  have u17 : ¬ P 131 := fun opp => c2081 opp u3 arg1
  have u18 : ¬ P 413 := fun opp => c2435 opp arg7 u3 arg1
  have u19 : ¬ P 128 := fun opp => c2095 opp arg6 arg1
  have u20 : ¬ P 132 := fun opp => c2075 opp arg6 arg1
  have u21 : ¬ P 95 := fun opp => c2199 opp u5 u11
  have u22 : ¬ P 99 := fun opp => c2191 opp u5 u11
  have u23 : ¬ P 115 := fun opp => c2143 opp u5 arg6
  have u24 : ¬ P 119 := fun opp => c2127 opp u5 arg6
  have u25 : ¬ P 130 := fun opp => c2084 opp arg0 arg6
  have u26 : ¬ P 126 := fun opp => c2104 opp arg0 u3
  have u27 : ¬ P 122 := fun opp => c2120 opp arg0 u3
  have u28 : P 118 := Classical.byContradiction fun opp => c2954 arg0 u23 u24 u27 u16 u17 u14 u15 u26 u19 u20 arg6 arg4 u3 opp u25
  have u29 : ¬ P 98 := fun opp => c2128 u28 opp arg7
  have u30 : ¬ P 23 := fun opp => c2963 opp u21 u22 u9 u10 u7 u8 u12 u13 u11 u4 arg5 arg2 u29
  have u31 : ¬ P 409 := fun opp => c982 opp u1 u30
  exact c2964 arg0 u1 u18 u31 arg3 u30 u0

private theorem r3026 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3001 : C3001 P)
    (c3000 : C3000 P)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3008 : C3008 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2325 : C2325 P)
    (c3022 : C3022 P)
    (c52 : C52 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c41 : C41 P)
    (c2137 : C2137 P)
    (c3023 : C3023 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c1979 : C1979 P)
    (c1638 : C1638 P)
    (c1626 : C1626 P)
    (c1615 : C1615 P)
    (c1605 : C1605 P)
    (c2195 : C2195 P)
    (c1017 : C1017 P)
    (c960 : C960 P)
    (c11 : C11 P)
    (c1966 : C1966 P)
    (c1963 : C1963 P)
    (c1954 : C1954 P)
    (c1949 : C1949 P)
    (c15 : C15 P)
    (c1938 : C1938 P)
    (c1933 : C1933 P)
    (c1922 : C1922 P)
    (c1915 : C1915 P)
    (c2185 : C2185 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c8 : C8 P)
    (c3021 : C3021 P)
    (c783 : C783 P)
    (c25 : C25 P)
    (c28 : C28 P)
    (c2456 : C2456 P)
    (c1641 : C1641 P)
    (c1667 : C1667 P)
    (c1643 : C1643 P)
    (c1669 : C1669 P)
    (c1572 : C1572 P)
    (c1580 : C1580 P)
    (c1595 : C1595 P)
    (c3024 : C3024 P)
    (c3025 : C3025 P)
    (c46 : C46 P)
    (c2965 : C2965 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c2961 : C2961 P)
    (c1646 : C1646 P)
    (c1657 : C1657 P)
    (c371 : C371 P)
    : C3026 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u5 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u6 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u7 : ¬ P 6 := fun opp => c13 opp arg1
  have u8 : ¬ P 3 := fun opp => c6 opp u7
  have u9 : ¬ P 2 := fun opp => c5 opp u8
  have u10 : ¬ P 21 := fun opp => c2325 arg2 opp u9
  have u11 : P 27 := Classical.byContradiction fun opp => c3022 opp arg2
  have u12 : P 31 := Classical.byContradiction fun opp => c52 u11 opp
  have u13 : ¬ P 194 := fun opp => c1816 opp u11 arg1
  have u14 : ¬ P 193 := fun opp => c1826 opp u11 arg1
  have u15 : ¬ P 190 := fun opp => c1841 opp u11 arg1
  have u16 : ¬ P 189 := fun opp => c1846 opp u11 arg1
  have u17 : ¬ P 186 := fun opp => c1861 opp u11 u7
  have u18 : ¬ P 185 := fun opp => c1865 opp u11 u7
  have u19 : ¬ P 182 := fun opp => c1882 opp u11 u7
  have u20 : ¬ P 181 := fun opp => c1886 opp u11 u7
  have u21 : ¬ P 11 := fun opp => c21 opp u10
  have u22 : ¬ P 10 := fun opp => c20 opp u21
  have u23 : ¬ P 20 := fun opp => c41 opp u10
  have u24 : ¬ P 117 := fun opp => c2137 opp u11 u23
  have u25 : P 17 := Classical.byContradiction fun opp => c3023 opp u24 u22 u20 u19 u18 u17 u16 u15 u14 u13 arg1 u12
  have u26 : P 26 := Classical.byContradiction fun opp => c2960 opp u25
  have u27 : P 30 := Classical.byContradiction fun opp => c50 u26 opp
  have u28 : ¬ P 157 := fun opp => c1979 opp u27 u10
  have u29 : ¬ P 241 := fun opp => c1638 opp u27 u21
  have u30 : ¬ P 242 := fun opp => c1626 opp u27 u21
  have u31 : ¬ P 245 := fun opp => c1615 opp u27 u21
  have u32 : ¬ P 246 := fun opp => c1605 opp u27 u21
  have u33 : ¬ P 97 := fun opp => c2195 opp u26 u23
  have u34 : ¬ P 394 := fun opp => c1017 opp u26 u23
  have u35 : ¬ P 414 := fun opp => c960 opp u26 u23
  have u36 : ¬ P 5 := fun opp => c11 opp u7
  have u37 : ¬ P 161 := fun opp => c1966 opp u26 u36
  have u38 : ¬ P 162 := fun opp => c1963 opp u26 u36
  have u39 : ¬ P 165 := fun opp => c1954 opp u26 u36
  have u40 : ¬ P 166 := fun opp => c1949 opp u26 u36
  have u41 : ¬ P 7 := fun opp => c15 opp arg1
  have u42 : ¬ P 169 := fun opp => c1938 opp u26 u41
  have u43 : ¬ P 170 := fun opp => c1933 opp u26 u41
  have u44 : ¬ P 173 := fun opp => c1922 opp u26 u41
  have u45 : ¬ P 174 := fun opp => c1915 opp u26 u41
  have u46 : ¬ P 102 := fun opp => c2185 opp arg2 u23
  have u47 : ¬ P 1 := fun opp => c3 opp u9
  have u48 : ¬ P 0 := fun opp => c1 opp u47
  have u49 : ¬ P 4 := fun opp => c8 opp u36
  have u50 : P 9 := Classical.byContradiction fun opp => c3021 opp arg2
  have u51 : ¬ P 250 := fun opp => c783 opp arg2
  have u52 : ¬ P 12 := fun opp => c25 opp arg0
  have u53 : ¬ P 13 := fun opp => c28 opp arg0
  have u54 : ¬ P 393 := fun opp => c2456 opp u50 u8 u52
  have u55 : ¬ P 240 := fun opp => c1641 opp u21 u53
  have u56 : ¬ P 236 := fun opp => c1667 opp u21 u53
  have u57 : ¬ P 239 := fun opp => c1643 opp u22 u53
  have u58 : ¬ P 235 := fun opp => c1669 opp u22 u53
  have u59 : ¬ P 254 := fun opp => c1572 opp u27 u53
  have u60 : ¬ P 253 := fun opp => c1580 opp u27 u53
  have u61 : ¬ P 249 := fun opp => c1595 opp u27 u53
  have u62 : ¬ P 22 := fun opp => c3024 opp u54 u34 u10
  have u63 : ¬ P 24 := fun opp => c3025 opp arg0 u33 u35 u24 u46 arg1 u50
  have u64 : ¬ P 23 := fun opp => c46 opp u63
  have u65 : ¬ P 16 := fun opp => c2965 u7 u63 u48 u47 u9 u64 u49 u36 u6 u41 u22 u21 u52 u53 arg0 arg1 u8 u25 u2 u5 u4 u10 u62 u23 opp u3 u26 u11 u1 u0 u27 u12
  have u66 : ¬ P 252 := fun opp => c1582 opp u53 u65
  have u67 : ¬ P 248 := fun opp => c1598 opp u53 u65
  have u68 : ¬ P 251 := fun opp => c1584 opp u21 u65
  have u69 : ¬ P 244 := fun opp => c1618 opp u21 u65
  have u70 : ¬ P 247 := fun opp => c1600 opp u22 u65
  have u71 : ¬ P 243 := fun opp => c1620 opp u22 u65
  have u72 : P 158 := Classical.byContradiction fun opp => c2961 u65 u28 u38 u42 u43 u44 u45 u41 u37 u39 u40 u36 opp u49
  have u73 : ¬ P 238 := fun opp => c1646 opp u72 u9
  have u74 : ¬ P 237 := fun opp => c1657 opp u72 u9
  exact c371 u58 u56 u74 u73 u57 u55 u29 u30 u71 u69 u31 u32 u70 u67 u61 u51 u68 u66 u60 u59

private theorem r3027 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c3009 : C3009 P)
    (c3000 : C3000 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3014 : C3014 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c29 : C29 P)
    (c1011 : C1011 P)
    (c1004 : C1004 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c1430 : C1430 P)
    (c1412 : C1412 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c26 : C26 P)
    (c985 : C985 P)
    (c995 : C995 P)
    (c996 : C996 P)
    (c998 : C998 P)
    (c1002 : C1002 P)
    (c1003 : C1003 P)
    (c1005 : C1005 P)
    (c1009 : C1009 P)
    (c1010 : C1010 P)
    (c982 : C982 P)
    (c977 : C977 P)
    (c983 : C983 P)
    (c1373 : C1373 P)
    (c1385 : C1385 P)
    (c1359 : C1359 P)
    (c1366 : C1366 P)
    (c1367 : C1367 P)
    (c1394 : C1394 P)
    (c1407 : C1407 P)
    (c1416 : C1416 P)
    (c1425 : C1425 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c619 : C619 P)
    (c464 : C464 P)
    (c2970 : C2970 P)
    : C3027 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u5 : ¬ P 407 := fun opp => c3014 opp
  have u6 : ¬ P 311 := fun opp => c3011 opp
  have u7 : ¬ P 307 := fun opp => c3012 opp
  have u8 : P 24 := Classical.byContradiction fun opp => c29 arg1 opp
  have u9 : ¬ P 395 := fun opp => c1011 opp u2 u8
  have u10 : ¬ P 399 := fun opp => c1004 opp u2 u8
  have u11 : ¬ P 403 := fun opp => c997 opp u1 u8
  have u12 : ¬ P 411 := fun opp => c976 opp u1 u8
  have u13 : ¬ P 412 := fun opp => c975 opp u0 u8
  have u14 : ¬ P 295 := fun opp => c1430 opp u4 arg1
  have u15 : ¬ P 299 := fun opp => c1412 opp u4 arg1
  have u16 : ¬ P 303 := fun opp => c1390 opp u3 arg1
  have u17 : ¬ P 312 := fun opp => c1352 opp u0 arg1
  have u18 : ¬ P 13 := fun opp => c26 opp arg0
  have u19 : ¬ P 406 := fun opp => c985 opp u8 arg0
  have u20 : ¬ P 405 := fun opp => c995 opp u8 arg0
  have u21 : ¬ P 404 := fun opp => c996 opp u8 arg0
  have u22 : ¬ P 402 := fun opp => c998 opp u8 arg0
  have u23 : ¬ P 401 := fun opp => c1002 opp u8 arg0
  have u24 : ¬ P 400 := fun opp => c1003 opp u8 arg0
  have u25 : ¬ P 398 := fun opp => c1005 opp u8 arg0
  have u26 : ¬ P 397 := fun opp => c1009 opp u8 arg0
  have u27 : ¬ P 396 := fun opp => c1010 opp u8 arg0
  have u28 : ¬ P 409 := fun opp => c982 opp u2 arg0
  have u29 : ¬ P 410 := fun opp => c977 opp u2 arg0
  have u30 : ¬ P 408 := fun opp => c983 opp u2 arg0
  have u31 : ¬ P 306 := fun opp => c1373 opp u3 u18
  have u32 : ¬ P 305 := fun opp => c1385 opp u3 u18
  have u33 : ¬ P 310 := fun opp => c1359 opp u4 u18
  have u34 : ¬ P 309 := fun opp => c1366 opp u4 u18
  have u35 : ¬ P 308 := fun opp => c1367 opp u4 u18
  have u36 : ¬ P 302 := fun opp => c1394 opp u4 u18
  have u37 : ¬ P 301 := fun opp => c1407 opp u4 u18
  have u38 : ¬ P 298 := fun opp => c1416 opp u4 u18
  have u39 : ¬ P 297 := fun opp => c1425 opp u4 u18
  have u40 : ¬ P 304 := fun opp => c1388 opp arg1 u18
  have u41 : ¬ P 300 := fun opp => c1410 opp arg1 u18
  have u42 : ¬ P 296 := fun opp => c1427 opp arg1 u18
  have u43 : P 413 := Classical.byContradiction fun opp => c619 u9 u27 u26 u25 u10 u24 u23 u22 u11 u21 u20 u19 u5 u30 u28 u29 u12 u13 opp arg3
  have u44 : P 313 := Classical.byContradiction fun opp => c464 u14 u42 u39 u38 u15 u41 u37 u36 u16 u40 u32 u31 u7 u35 u34 u33 u6 u17 opp arg2
  exact c2970 u44 u43

private theorem r3028 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2943 : C2943 P)
    (c3008 : C3008 P)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3000 : C3000 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2325 : C2325 P)
    (c41 : C41 P)
    (c3022 : C3022 P)
    (c52 : C52 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c2137 : C2137 P)
    (c3023 : C3023 P)
    (c2960 : C2960 P)
    (c960 : C960 P)
    (c50 : C50 P)
    (c1340 : C1340 P)
    (c3026 : C3026 P)
    (c3027 : C3027 P)
    (c2189 : C2189 P)
    (c2178 : C2178 P)
    (c2175 : C2175 P)
    (c15 : C15 P)
    (c2166 : C2166 P)
    (c2162 : C2162 P)
    (c2152 : C2152 P)
    (c2147 : C2147 P)
    (c29 : C29 P)
    (c1979 : C1979 P)
    (c2195 : C2195 P)
    (c1017 : C1017 P)
    (c11 : C11 P)
    (c1966 : C1966 P)
    (c1963 : C1963 P)
    (c1954 : C1954 P)
    (c1949 : C1949 P)
    (c1938 : C1938 P)
    (c1933 : C1933 P)
    (c1922 : C1922 P)
    (c1915 : C1915 P)
    (c2185 : C2185 P)
    (c3 : C3 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c1 : C1 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c8 : C8 P)
    (c3021 : C3021 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c154 : C154 P)
    (c1020 : C1020 P)
    (c1973 : C1973 P)
    (c3024 : C3024 P)
    (c2961 : C2961 P)
    (c24 : C24 P)
    (c718 : C718 P)
    : C3028 P := by
  intro arg0 arg1 arg2
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u6 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u7 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : ¬ P 6 := fun opp => c13 opp arg1
  have u10 : ¬ P 3 := fun opp => c6 opp u9
  have u11 : ¬ P 2 := fun opp => c5 opp u10
  have u12 : ¬ P 21 := fun opp => c2325 arg2 opp u11
  have u13 : ¬ P 20 := fun opp => c41 opp u12
  have u14 : P 27 := Classical.byContradiction fun opp => c3022 opp arg2
  have u15 : P 31 := Classical.byContradiction fun opp => c52 u14 opp
  have u16 : ¬ P 194 := fun opp => c1816 opp u14 arg1
  have u17 : ¬ P 193 := fun opp => c1826 opp u14 arg1
  have u18 : ¬ P 190 := fun opp => c1841 opp u14 arg1
  have u19 : ¬ P 189 := fun opp => c1846 opp u14 arg1
  have u20 : ¬ P 186 := fun opp => c1861 opp u14 u9
  have u21 : ¬ P 185 := fun opp => c1865 opp u14 u9
  have u22 : ¬ P 182 := fun opp => c1882 opp u14 u9
  have u23 : ¬ P 181 := fun opp => c1886 opp u14 u9
  have u24 : ¬ P 11 := fun opp => c21 opp u12
  have u25 : ¬ P 10 := fun opp => c20 opp u24
  have u26 : ¬ P 117 := fun opp => c2137 opp u14 u13
  have u27 : P 17 := Classical.byContradiction fun opp => c3023 opp u26 u25 u23 u22 u21 u20 u19 u18 u17 u16 arg1 u15
  have u28 : P 26 := Classical.byContradiction fun opp => c2960 opp u27
  have u29 : ¬ P 414 := fun opp => c960 opp u28 u13
  have u30 : P 30 := Classical.byContradiction fun opp => c50 u28 opp
  have u31 : ¬ P 314 := fun opp => c1340 opp u30 u24
  have u32 : P 14 := Classical.byContradiction fun opp => c3026 opp arg1 arg2
  have u33 : P 23 := Classical.byContradiction fun opp => c3027 opp u32 u31 u29
  have u34 : ¬ P 101 := fun opp => c2189 opp u33 u11
  have u35 : ¬ P 105 := fun opp => c2178 opp u33 u11
  have u36 : ¬ P 106 := fun opp => c2175 opp u33 u11
  have u37 : ¬ P 7 := fun opp => c15 opp arg1
  have u38 : ¬ P 109 := fun opp => c2166 opp u33 u37
  have u39 : ¬ P 110 := fun opp => c2162 opp u33 u37
  have u40 : ¬ P 113 := fun opp => c2152 opp u33 u37
  have u41 : ¬ P 114 := fun opp => c2147 opp u33 u37
  have u42 : P 24 := Classical.byContradiction fun opp => c29 u32 opp
  have u43 : ¬ P 157 := fun opp => c1979 opp u30 u12
  have u44 : ¬ P 97 := fun opp => c2195 opp u28 u13
  have u45 : ¬ P 394 := fun opp => c1017 opp u28 u13
  have u46 : ¬ P 5 := fun opp => c11 opp u9
  have u47 : ¬ P 161 := fun opp => c1966 opp u28 u46
  have u48 : ¬ P 162 := fun opp => c1963 opp u28 u46
  have u49 : ¬ P 165 := fun opp => c1954 opp u28 u46
  have u50 : ¬ P 166 := fun opp => c1949 opp u28 u46
  have u51 : ¬ P 169 := fun opp => c1938 opp u28 u37
  have u52 : ¬ P 170 := fun opp => c1933 opp u28 u37
  have u53 : ¬ P 173 := fun opp => c1922 opp u28 u37
  have u54 : ¬ P 174 := fun opp => c1915 opp u28 u37
  have u55 : ¬ P 102 := fun opp => c2185 opp arg2 u13
  have u56 : ¬ P 1 := fun opp => c3 opp u11
  have u57 : ¬ P 95 := fun opp => c2199 opp u56 u37
  have u58 : ¬ P 99 := fun opp => c2191 opp u56 u37
  have u59 : ¬ P 0 := fun opp => c1 opp u56
  have u60 : ¬ P 96 := fun opp => c2198 opp u11 u37
  have u61 : ¬ P 100 := fun opp => c2190 opp u11 u37
  have u62 : ¬ P 4 := fun opp => c8 opp u46
  have u63 : P 9 := Classical.byContradiction fun opp => c3021 opp arg2
  have u64 : ¬ P 112 := fun opp => c2156 opp u37 arg0
  have u65 : ¬ P 108 := fun opp => c2172 opp u37 arg0
  have u66 : ¬ P 111 := fun opp => c2159 opp u11 arg0
  have u67 : ¬ P 104 := fun opp => c2182 opp u11 arg0
  have u68 : ¬ P 107 := fun opp => c2173 opp u56 arg0
  have u69 : ¬ P 103 := fun opp => c2183 opp u56 arg0
  have u70 : P 98 := Classical.byContradiction fun opp => c154 u57 u60 u44 opp u58 u61 u34 u55 u69 u67 u35 u36 u68 u65 u38 u39 u66 u64 u40 u41
  have u71 : ¬ P 393 := fun opp => c1020 opp u70 u15
  have u72 : ¬ P 158 := fun opp => c1973 opp u70 u25
  have u73 : ¬ P 22 := fun opp => c3024 opp u71 u45 u12
  have u74 : P 16 := Classical.byContradiction fun opp => c2961 opp u43 u48 u51 u52 u53 u54 u37 u47 u49 u50 u46 u72 u62
  have u75 : ¬ P 12 := fun opp => c24 opp u73
  exact c718 u59 u56 u11 u10 u62 u46 u9 u37 arg1 u63 u25 u24 u75 arg0 u32 u8 u74 u27 u7 u6 u13 u12 u73 u33 u42 u5 u28 u14 u4 u3 u30 u15 u2 u1 u0

private theorem r3029 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2943 : C2943 P)
    (c3008 : C3008 P)
    (c3009 : C3009 P)
    (c3003 : C3003 P)
    (c3000 : C3000 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c3028 : C3028 P)
    (c27 : C27 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2325 : C2325 P)
    (c41 : C41 P)
    (c3022 : C3022 P)
    (c52 : C52 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c21 : C21 P)
    (c20 : C20 P)
    (c2137 : C2137 P)
    (c3023 : C3023 P)
    (c2960 : C2960 P)
    (c960 : C960 P)
    (c50 : C50 P)
    (c1340 : C1340 P)
    (c3026 : C3026 P)
    (c3027 : C3027 P)
    (c29 : C29 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c15 : C15 P)
    (c3021 : C3021 P)
    (c24 : C24 P)
    (c719 : C719 P)
    : C3029 P := by
  intro arg0 arg1 arg2
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u6 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u7 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u8 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u9 : P 13 := Classical.byContradiction fun opp => c3028 opp arg1 arg2
  have u10 : P 16 := Classical.byContradiction fun opp => c27 u9 opp
  have u11 : ¬ P 6 := fun opp => c13 opp arg1
  have u12 : ¬ P 3 := fun opp => c6 opp u11
  have u13 : ¬ P 2 := fun opp => c5 opp u12
  have u14 : ¬ P 21 := fun opp => c2325 arg2 opp u13
  have u15 : ¬ P 20 := fun opp => c41 opp u14
  have u16 : P 27 := Classical.byContradiction fun opp => c3022 opp arg2
  have u17 : P 31 := Classical.byContradiction fun opp => c52 u16 opp
  have u18 : ¬ P 194 := fun opp => c1816 opp u16 arg1
  have u19 : ¬ P 193 := fun opp => c1826 opp u16 arg1
  have u20 : ¬ P 190 := fun opp => c1841 opp u16 arg1
  have u21 : ¬ P 189 := fun opp => c1846 opp u16 arg1
  have u22 : ¬ P 186 := fun opp => c1861 opp u16 u11
  have u23 : ¬ P 185 := fun opp => c1865 opp u16 u11
  have u24 : ¬ P 182 := fun opp => c1882 opp u16 u11
  have u25 : ¬ P 181 := fun opp => c1886 opp u16 u11
  have u26 : ¬ P 11 := fun opp => c21 opp u14
  have u27 : ¬ P 10 := fun opp => c20 opp u26
  have u28 : ¬ P 117 := fun opp => c2137 opp u16 u15
  have u29 : P 17 := Classical.byContradiction fun opp => c3023 opp u28 u27 u25 u24 u23 u22 u21 u20 u19 u18 arg1 u17
  have u30 : P 26 := Classical.byContradiction fun opp => c2960 opp u29
  have u31 : ¬ P 414 := fun opp => c960 opp u30 u15
  have u32 : P 30 := Classical.byContradiction fun opp => c50 u30 opp
  have u33 : ¬ P 314 := fun opp => c1340 opp u32 u26
  have u34 : P 14 := Classical.byContradiction fun opp => c3026 opp arg1 arg2
  have u35 : P 23 := Classical.byContradiction fun opp => c3027 opp u34 u33 u31
  have u36 : P 24 := Classical.byContradiction fun opp => c29 u34 opp
  have u37 : ¬ P 1 := fun opp => c3 opp u13
  have u38 : ¬ P 0 := fun opp => c1 opp u37
  have u39 : ¬ P 5 := fun opp => c11 opp u11
  have u40 : ¬ P 4 := fun opp => c8 opp u39
  have u41 : ¬ P 7 := fun opp => c15 opp arg1
  have u42 : P 9 := Classical.byContradiction fun opp => c3021 opp arg2
  have u43 : ¬ P 12 := fun opp => c24 opp arg0
  exact c719 u38 u37 u13 u12 u40 u39 u11 u41 arg1 u42 u27 u26 u43 u9 u34 u8 u10 u29 u7 u6 u15 u14 arg0 u35 u36 u5 u30 u16 u4 u3 u32 u17 u2 u1 u0

private theorem r3030 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3022 : C3022 P)
    (c52 : C52 P)
    (c13 : C13 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c6 : C6 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c5 : C5 P)
    (c2325 : C2325 P)
    (c21 : C21 P)
    (c41 : C41 P)
    (c20 : C20 P)
    (c2137 : C2137 P)
    (c3023 : C3023 P)
    (c2960 : C2960 P)
    (c1075 : C1075 P)
    (c1017 : C1017 P)
    (c3026 : C3026 P)
    (c29 : C29 P)
    (c1097 : C1097 P)
    (c1088 : C1088 P)
    (c1094 : C1094 P)
    (c1095 : C1095 P)
    (c3029 : C3029 P)
    (c1086 : C1086 P)
    (c1112 : C1112 P)
    (c1083 : C1083 P)
    (c1128 : C1128 P)
    (c1139 : C1139 P)
    (c1130 : C1130 P)
    (c1136 : C1136 P)
    (c1101 : C1101 P)
    (c1110 : C1110 P)
    (c1115 : C1115 P)
    (c1126 : C1126 P)
    (c1137 : C1137 P)
    (c1109 : C1109 P)
    (c1125 : C1125 P)
    (c3024 : C3024 P)
    (c557 : C557 P)
    (c1019 : C1019 P)
    : C3030 P := by
  intro arg0 arg1
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 27 := Classical.byContradiction fun opp => c3022 opp arg1
  have u2 : P 31 := Classical.byContradiction fun opp => c52 u1 opp
  have u3 : ¬ P 6 := fun opp => c13 opp arg0
  have u4 : ¬ P 194 := fun opp => c1816 opp u1 arg0
  have u5 : ¬ P 193 := fun opp => c1826 opp u1 arg0
  have u6 : ¬ P 190 := fun opp => c1841 opp u1 arg0
  have u7 : ¬ P 189 := fun opp => c1846 opp u1 arg0
  have u8 : ¬ P 3 := fun opp => c6 opp u3
  have u9 : ¬ P 186 := fun opp => c1861 opp u1 u3
  have u10 : ¬ P 185 := fun opp => c1865 opp u1 u3
  have u11 : ¬ P 182 := fun opp => c1882 opp u1 u3
  have u12 : ¬ P 181 := fun opp => c1886 opp u1 u3
  have u13 : ¬ P 2 := fun opp => c5 opp u8
  have u14 : ¬ P 21 := fun opp => c2325 arg1 opp u13
  have u15 : ¬ P 11 := fun opp => c21 opp u14
  have u16 : ¬ P 20 := fun opp => c41 opp u14
  have u17 : ¬ P 10 := fun opp => c20 opp u15
  have u18 : ¬ P 117 := fun opp => c2137 opp u1 u16
  have u19 : P 17 := Classical.byContradiction fun opp => c3023 opp u18 u17 u12 u11 u10 u9 u7 u6 u5 u4 arg0 u2
  have u20 : P 26 := Classical.byContradiction fun opp => c2960 opp u19
  have u21 : ¬ P 374 := fun opp => c1075 opp u20 u14
  have u22 : ¬ P 394 := fun opp => c1017 opp u20 u16
  have u23 : P 14 := Classical.byContradiction fun opp => c3026 opp arg0 arg1
  have u24 : P 24 := Classical.byContradiction fun opp => c29 u23 opp
  have u25 : ¬ P 367 := fun opp => c1097 opp u1 u24
  have u26 : ¬ P 370 := fun opp => c1088 opp u24 u16
  have u27 : ¬ P 369 := fun opp => c1094 opp u24 u16
  have u28 : ¬ P 368 := fun opp => c1095 opp u24 u16
  have u29 : P 22 := Classical.byContradiction fun opp => c3029 opp arg0 arg1
  have u30 : ¬ P 371 := fun opp => c1086 opp u1 u29
  have u31 : ¬ P 363 := fun opp => c1112 opp u1 u29
  have u32 : ¬ P 372 := fun opp => c1083 opp u2 u29
  have u33 : ¬ P 359 := fun opp => c1128 opp u24 u29
  have u34 : ¬ P 355 := fun opp => c1139 opp u24 u29
  have u35 : ¬ P 358 := fun opp => c1130 opp u29 u16
  have u36 : ¬ P 357 := fun opp => c1136 opp u29 u16
  have u37 : ¬ P 366 := fun opp => c1101 opp u29 u16
  have u38 : ¬ P 364 := fun opp => c1110 opp u29 u16
  have u39 : ¬ P 362 := fun opp => c1115 opp u29 u16
  have u40 : ¬ P 360 := fun opp => c1126 opp u29 u16
  have u41 : ¬ P 356 := fun opp => c1137 opp u29 u16
  have u42 : ¬ P 365 := fun opp => c1109 opp u29 u16
  have u43 : ¬ P 361 := fun opp => c1125 opp u29 u16
  have u44 : P 393 := Classical.byContradiction fun opp => c3024 u29 opp u22 u14
  have u45 : P 373 := Classical.byContradiction fun opp => c557 u34 u41 u36 u35 u33 u40 u43 u39 u31 u38 u42 u37 u25 u28 u27 u26 u30 u32 opp u21
  exact c1019 u44 u45 u0

private theorem r3031 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3030 : C3030 P)
    (c16 : C16 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c19 : C19 P)
    (c7 : C7 P)
    (c2 : C2 P)
    (c1 : C1 P)
    (c2326 : C2326 P)
    (c2325 : C2325 P)
    (c1075 : C1075 P)
    (c1017 : C1017 P)
    (c29 : C29 P)
    (c1095 : C1095 P)
    (c1094 : C1094 P)
    (c1088 : C1088 P)
    (c3022 : C3022 P)
    (c1097 : C1097 P)
    (c52 : C52 P)
    (c1086 : C1086 P)
    (c1112 : C1112 P)
    (c1083 : C1083 P)
    (c1128 : C1128 P)
    (c1139 : C1139 P)
    (c1130 : C1130 P)
    (c1136 : C1136 P)
    (c1101 : C1101 P)
    (c1110 : C1110 P)
    (c1115 : C1115 P)
    (c1126 : C1126 P)
    (c1137 : C1137 P)
    (c1109 : C1109 P)
    (c1125 : C1125 P)
    (c3024 : C3024 P)
    (c557 : C557 P)
    (c1019 : C1019 P)
    : C3031 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 8 := Classical.byContradiction fun opp => c3030 opp arg2
  have u2 : P 14 := Classical.byContradiction fun opp => c16 u1 opp
  have u3 : P 17 := Classical.byContradiction fun opp => c30 u2 opp
  have u4 : P 26 := Classical.byContradiction fun opp => c2960 opp u3
  have u5 : ¬ P 10 := fun opp => c19 opp arg1
  have u6 : ¬ P 4 := fun opp => c7 opp u5
  have u7 : ¬ P 1 := fun opp => c2 opp u6
  have u8 : ¬ P 0 := fun opp => c1 opp u7
  have u9 : ¬ P 2 := fun opp => c2326 arg2 opp u8
  have u10 : ¬ P 21 := fun opp => c2325 arg2 opp u9
  have u11 : ¬ P 374 := fun opp => c1075 opp u4 u10
  have u12 : ¬ P 394 := fun opp => c1017 opp u4 arg1
  have u13 : P 24 := Classical.byContradiction fun opp => c29 u2 opp
  have u14 : ¬ P 368 := fun opp => c1095 opp u13 arg1
  have u15 : ¬ P 369 := fun opp => c1094 opp u13 arg1
  have u16 : ¬ P 370 := fun opp => c1088 opp u13 arg1
  have u17 : P 27 := Classical.byContradiction fun opp => c3022 opp arg2
  have u18 : ¬ P 367 := fun opp => c1097 opp u17 u13
  have u19 : P 31 := Classical.byContradiction fun opp => c52 u17 opp
  have u20 : ¬ P 371 := fun opp => c1086 opp u17 arg0
  have u21 : ¬ P 363 := fun opp => c1112 opp u17 arg0
  have u22 : ¬ P 372 := fun opp => c1083 opp u19 arg0
  have u23 : ¬ P 359 := fun opp => c1128 opp u13 arg0
  have u24 : ¬ P 355 := fun opp => c1139 opp u13 arg0
  have u25 : ¬ P 358 := fun opp => c1130 opp arg0 arg1
  have u26 : ¬ P 357 := fun opp => c1136 opp arg0 arg1
  have u27 : ¬ P 366 := fun opp => c1101 opp arg0 arg1
  have u28 : ¬ P 364 := fun opp => c1110 opp arg0 arg1
  have u29 : ¬ P 362 := fun opp => c1115 opp arg0 arg1
  have u30 : ¬ P 360 := fun opp => c1126 opp arg0 arg1
  have u31 : ¬ P 356 := fun opp => c1137 opp arg0 arg1
  have u32 : ¬ P 365 := fun opp => c1109 opp arg0 arg1
  have u33 : ¬ P 361 := fun opp => c1125 opp arg0 arg1
  have u34 : P 393 := Classical.byContradiction fun opp => c3024 arg0 opp u12 u10
  have u35 : P 373 := Classical.byContradiction fun opp => c557 u24 u31 u26 u25 u23 u30 u33 u29 u21 u28 u32 u27 u18 u14 u15 u16 u20 u22 opp u11
  exact c1019 u34 u35 u0

private theorem r3032 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c3008 : C3008 P)
    (c2943 : C2943 P)
    (c2944 : C2944 P)
    (c721 : C721 P)
    (c720 : C720 P)
    : C3032 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u6 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u9 : ¬ P 7 := fun opp => c721 arg2 arg3 arg4 arg5 arg6 arg7 arg13 opp arg8 arg9 arg10 arg11 arg12 arg0 arg14 u0 arg1 arg16 u1 u2 arg17 arg18 arg19 arg20 arg21 u3 arg22 arg23 u4 u5 arg24 arg15 u6 u7 u8
  exact c720 arg2 arg3 arg4 arg5 arg6 arg7 arg13 u9 arg8 arg9 arg10 arg11 arg12 arg0 arg14 u0 arg1 arg16 u1 u2 arg17 arg18 arg19 arg20 arg21 u3 arg22 arg23 u4 u5 arg24 arg15 u6 u7 u8

private theorem r3034 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2943 : C2943 P)
    (c2999 : C2999 P)
    (c3005 : C3005 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c19 : C19 P)
    (c7 : C7 P)
    (c2 : C2 P)
    (c1 : C1 P)
    (c2326 : C2326 P)
    (c3030 : C3030 P)
    (c16 : C16 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c960 : C960 P)
    (c50 : C50 P)
    (c2325 : C2325 P)
    (c21 : C21 P)
    (c1340 : C1340 P)
    (c3027 : C3027 P)
    (c1671 : C1671 P)
    (c1430 : C1430 P)
    (c1412 : C1412 P)
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c29 : C29 P)
    (c3021 : C3021 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c1695 : C1695 P)
    (c14 : C14 P)
    (c1373 : C1373 P)
    (c1385 : C1385 P)
    (c1359 : C1359 P)
    (c1366 : C1366 P)
    (c1367 : C1367 P)
    (c1394 : C1394 P)
    (c1407 : C1407 P)
    (c1416 : C1416 P)
    (c1425 : C1425 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c1687 : C1687 P)
    (c1690 : C1690 P)
    (c1698 : C1698 P)
    (c1702 : C1702 P)
    (c1693 : C1693 P)
    (c1704 : C1704 P)
    (c1712 : C1712 P)
    (c1717 : C1717 P)
    (c1718 : C1718 P)
    (c1724 : C1724 P)
    (c1729 : C1729 P)
    (c1730 : C1730 P)
    (c464 : C464 P)
    (c340 : C340 P)
    (c1347 : C1347 P)
    : C3034 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 311 := fun opp => c3011 opp
  have u5 : ¬ P 307 := fun opp => c3012 opp
  have u6 : ¬ P 10 := fun opp => c19 opp arg1
  have u7 : ¬ P 4 := fun opp => c7 opp u6
  have u8 : ¬ P 1 := fun opp => c2 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 2 := fun opp => c2326 arg2 opp u9
  have u11 : P 8 := Classical.byContradiction fun opp => c3030 opp arg2
  have u12 : P 14 := Classical.byContradiction fun opp => c16 u11 opp
  have u13 : P 17 := Classical.byContradiction fun opp => c30 u12 opp
  have u14 : P 26 := Classical.byContradiction fun opp => c2960 opp u13
  have u15 : ¬ P 414 := fun opp => c960 opp u14 arg1
  have u16 : P 30 := Classical.byContradiction fun opp => c50 u14 opp
  have u17 : ¬ P 21 := fun opp => c2325 arg2 opp u10
  have u18 : ¬ P 11 := fun opp => c21 opp u17
  have u19 : ¬ P 314 := fun opp => c1340 opp u16 u18
  have u20 : P 23 := Classical.byContradiction fun opp => c3027 opp u12 u19 u15
  have u21 : ¬ P 234 := fun opp => c1671 opp u20 u10
  have u22 : ¬ P 295 := fun opp => c1430 opp u2 u12
  have u23 : ¬ P 299 := fun opp => c1412 opp u2 u12
  have u24 : ¬ P 303 := fun opp => c1390 opp u3 u12
  have u25 : ¬ P 312 := fun opp => c1352 opp u1 u12
  have u26 : P 24 := Classical.byContradiction fun opp => c29 u12 opp
  have u27 : P 9 := Classical.byContradiction fun opp => c3021 opp arg2
  have u28 : ¬ P 215 := fun opp => c1732 opp u27 u11
  have u29 : ¬ P 219 := fun opp => c1720 opp u27 u11
  have u30 : ¬ P 223 := fun opp => c1709 opp u3 u11
  have u31 : ¬ P 231 := fun opp => c1683 opp u3 u11
  have u32 : ¬ P 232 := fun opp => c1679 opp u0 u11
  have u33 : ¬ P 227 := fun opp => c1695 opp u3 u27
  have u34 : ¬ P 7 := fun opp => c14 opp arg0
  have u35 : ¬ P 306 := fun opp => c1373 opp u3 arg0
  have u36 : ¬ P 305 := fun opp => c1385 opp u3 arg0
  have u37 : ¬ P 310 := fun opp => c1359 opp u2 arg0
  have u38 : ¬ P 309 := fun opp => c1366 opp u2 arg0
  have u39 : ¬ P 308 := fun opp => c1367 opp u2 arg0
  have u40 : ¬ P 302 := fun opp => c1394 opp u2 arg0
  have u41 : ¬ P 301 := fun opp => c1407 opp u2 arg0
  have u42 : ¬ P 298 := fun opp => c1416 opp u2 arg0
  have u43 : ¬ P 297 := fun opp => c1425 opp u2 arg0
  have u44 : ¬ P 304 := fun opp => c1388 opp u12 arg0
  have u45 : ¬ P 300 := fun opp => c1410 opp u12 arg0
  have u46 : ¬ P 296 := fun opp => c1427 opp u12 arg0
  have u47 : ¬ P 230 := fun opp => c1687 opp u27 u34
  have u48 : ¬ P 229 := fun opp => c1690 opp u27 u34
  have u49 : ¬ P 226 := fun opp => c1698 opp u3 u34
  have u50 : ¬ P 225 := fun opp => c1702 opp u3 u34
  have u51 : ¬ P 228 := fun opp => c1693 opp u27 u34
  have u52 : ¬ P 224 := fun opp => c1704 opp u11 u34
  have u53 : ¬ P 222 := fun opp => c1712 opp u11 u34
  have u54 : ¬ P 221 := fun opp => c1717 opp u11 u34
  have u55 : ¬ P 220 := fun opp => c1718 opp u11 u34
  have u56 : ¬ P 218 := fun opp => c1724 opp u11 u34
  have u57 : ¬ P 217 := fun opp => c1729 opp u11 u34
  have u58 : ¬ P 216 := fun opp => c1730 opp u11 u34
  have u59 : P 313 := Classical.byContradiction fun opp => c464 u22 u46 u43 u42 u23 u45 u41 u40 u24 u44 u36 u35 u5 u39 u38 u37 u4 u25 opp u19
  have u60 : P 233 := Classical.byContradiction fun opp => c340 u28 u58 u57 u56 u29 u55 u54 u53 u30 u52 u50 u49 u33 u51 u48 u47 u31 u32 opp u21
  exact c1347 u59 u60 u26

private theorem r3035 (P : Nat → Prop)
    (c3030 : C3030 P)
    (c16 : C16 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c29 : C29 P)
    (c3022 : C3022 P)
    (c52 : C52 P)
    (c3021 : C3021 P)
    (c19 : C19 P)
    (c960 : C960 P)
    (c7 : C7 P)
    (c2 : C2 P)
    (c1 : C1 P)
    (c2326 : C2326 P)
    (c2325 : C2325 P)
    (c21 : C21 P)
    (c9 : C9 P)
    (c1340 : C1340 P)
    (c3027 : C3027 P)
    (c3031 : C3031 P)
    (c24 : C24 P)
    (c12 : C12 P)
    (c3034 : C3034 P)
    (c6 : C6 P)
    (c27 : C27 P)
    (c3032 : C3032 P)
    : C3035 P := by
  intro arg0 arg1
  have u0 : P 8 := Classical.byContradiction fun opp => c3030 opp arg1
  have u1 : P 14 := Classical.byContradiction fun opp => c16 u0 opp
  have u2 : P 17 := Classical.byContradiction fun opp => c30 u1 opp
  have u3 : P 26 := Classical.byContradiction fun opp => c2960 opp u2
  have u4 : P 30 := Classical.byContradiction fun opp => c50 u3 opp
  have u5 : P 24 := Classical.byContradiction fun opp => c29 u1 opp
  have u6 : P 27 := Classical.byContradiction fun opp => c3022 opp arg1
  have u7 : P 31 := Classical.byContradiction fun opp => c52 u6 opp
  have u8 : P 9 := Classical.byContradiction fun opp => c3021 opp arg1
  have u9 : ¬ P 10 := fun opp => c19 opp arg0
  have u10 : ¬ P 414 := fun opp => c960 opp u3 arg0
  have u11 : ¬ P 4 := fun opp => c7 opp u9
  have u12 : ¬ P 1 := fun opp => c2 opp u11
  have u13 : ¬ P 0 := fun opp => c1 opp u12
  have u14 : ¬ P 2 := fun opp => c2326 arg1 opp u13
  have u15 : ¬ P 21 := fun opp => c2325 arg1 opp u14
  have u16 : ¬ P 11 := fun opp => c21 opp u15
  have u17 : ¬ P 5 := fun opp => c9 opp u16
  have u18 : ¬ P 314 := fun opp => c1340 opp u4 u16
  have u19 : P 23 := Classical.byContradiction fun opp => c3027 opp u1 u18 u10
  have u20 : ¬ P 22 := fun opp => c3031 opp arg0 arg1
  have u21 : ¬ P 12 := fun opp => c24 opp u20
  have u22 : ¬ P 6 := fun opp => c12 opp u21
  have u23 : P 13 := Classical.byContradiction fun opp => c3034 opp arg0 arg1
  have u24 : ¬ P 3 := fun opp => c6 opp u22
  have u25 : P 16 := Classical.byContradiction fun opp => c27 u23 opp
  exact c3032 u23 u25 u13 u12 u14 u24 u11 u17 u0 u8 u9 u16 u21 u22 u1 u7 u2 arg0 u15 u20 u19 u5 u3 u6 u4

private theorem r3036 (P : Nat → Prop)
    (c2325 : C2325 P)
    (c4 : C4 P)
    (c2326 : C2326 P)
    (c9 : C9 P)
    (c104 : C104 P)
    : C3036 P := by
  intro arg0 arg1
  have u0 : P 2 := Classical.byContradiction fun opp => c2325 arg1 arg0 opp
  have u1 : P 5 := Classical.byContradiction fun opp => c4 u0 opp
  have u2 : P 0 := Classical.byContradiction fun opp => c2326 arg1 u0 opp
  have u3 : P 11 := Classical.byContradiction fun opp => c9 u1 opp
  exact c104 arg1 u2 u0 u1 u3 arg0

private theorem r3037 (P : Nat → Prop)
    (c3035 : C3035 P)
    (c41 : C41 P)
    (c3036 : C3036 P)
    : C3037 P := by
  intro arg0
  have u0 : P 20 := Classical.byContradiction fun opp => c3035 opp arg0
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  exact c3036 u1 arg0

private theorem r3038 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3008 : C3008 P)
    (c3009 : C3009 P)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c2944 : C2944 P)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3014 : C3014 P)
    (c3003 : C3003 P)
    (c3004 : C3004 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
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
    (c28 : C28 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c997 : C997 P)
    (c976 : C976 P)
    (c975 : C975 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c43 : C43 P)
    (c1047 : C1047 P)
    (c1026 : C1026 P)
    (c1023 : C1023 P)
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
    (c595 : C595 P)
    (c589 : C589 P)
    (c618 : C618 P)
    (c612 : C612 P)
    (c609 : C609 P)
    (c606 : C606 P)
    (c603 : C603 P)
    (c600 : C600 P)
    (c597 : C597 P)
    (c594 : C594 P)
    (c591 : C591 P)
    (c1062 : C1062 P)
    (c1132 : C1132 P)
    (c2461 : C2461 P)
    (c2487 : C2487 P)
    (c495 : C495 P)
    (c1006 : C1006 P)
    (c619 : C619 P)
    (c736 : C736 P)
    (c986 : C986 P)
    (c588 : C588 P)
    : C3038 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u6 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u7 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u8 : ¬ P 331 := fun opp => c3006 opp
  have u9 : ¬ P 327 := fun opp => c3007 opp
  have u10 : ¬ P 407 := fun opp => c3014 opp
  have u11 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u12 : ¬ P 387 := fun opp => c3004 opp
  have u13 : P 16 := Classical.byContradiction fun opp => c27 arg8 opp
  have u14 : P 17 := Classical.byContradiction fun opp => c35 u13 opp
  have u15 : ¬ P 332 := fun opp => c1244 opp u5 u14
  have u16 : ¬ P 330 := fun opp => c519 opp u13 u14 u3 u4 u5
  have u17 : ¬ P 328 := fun opp => c516 opp u13 u14 u3 u4 u5
  have u18 : ¬ P 326 := fun opp => c513 opp u13 u14 u3 u4 u5
  have u19 : ¬ P 324 := fun opp => c510 opp u13 u14 u3 u4 u5
  have u20 : ¬ P 323 := fun opp => c508 opp u13 u14 u3 u4 u5
  have u21 : ¬ P 322 := fun opp => c507 opp u13 u14 u3 u4 u5
  have u22 : ¬ P 320 := fun opp => c504 opp u13 u14 u3 u4 u5
  have u23 : ¬ P 318 := fun opp => c501 opp u13 u14 u3 u4 u5
  have u24 : ¬ P 316 := fun opp => c498 opp u13 u14 u3 u4 u5
  have u25 : ¬ P 319 := fun opp => c502 opp u13 u14 u3 u4 u5
  have u26 : ¬ P 315 := fun opp => c496 opp u13 u14 u3 u4 u5
  have u27 : ¬ P 334 := fun opp => c525 opp u13 u14 u3 u4 u5
  have u28 : P 14 := Classical.byContradiction fun opp => c28 arg8 opp
  have u29 : P 23 := Classical.byContradiction fun opp => c42 arg9 opp
  have u30 : P 24 := Classical.byContradiction fun opp => c46 u29 opp
  have u31 : ¬ P 403 := fun opp => c997 opp u2 u30
  have u32 : ¬ P 411 := fun opp => c976 opp u2 u30
  have u33 : ¬ P 412 := fun opp => c975 opp u7 u30
  have u34 : P 26 := Classical.byContradiction fun opp => c45 u29 opp
  have u35 : P 30 := Classical.byContradiction fun opp => c50 u34 opp
  have u36 : P 22 := Classical.byContradiction fun opp => c43 arg9 opp
  have u37 : ¬ P 383 := fun opp => c1047 opp u11 u36
  have u38 : ¬ P 391 := fun opp => c1026 opp u11 u36
  have u39 : ¬ P 392 := fun opp => c1023 opp u1 u36
  have u40 : ¬ P 399 := fun opp => c626 opp u29 u30 u0 u2 u7
  have u41 : ¬ P 395 := fun opp => c620 opp u29 u30 u0 u2 u7
  have u42 : ¬ P 410 := fun opp => c643 opp u29 u30 u0 u2 u7
  have u43 : ¬ P 408 := fun opp => c640 opp u29 u30 u0 u2 u7
  have u44 : ¬ P 406 := fun opp => c637 opp u29 u30 u0 u2 u7
  have u45 : ¬ P 404 := fun opp => c634 opp u29 u30 u0 u2 u7
  have u46 : ¬ P 402 := fun opp => c631 opp u29 u30 u0 u2 u7
  have u47 : ¬ P 400 := fun opp => c628 opp u29 u30 u0 u2 u7
  have u48 : ¬ P 398 := fun opp => c625 opp u29 u30 u0 u2 u7
  have u49 : ¬ P 396 := fun opp => c622 opp u29 u30 u0 u2 u7
  have u50 : ¬ P 414 := fun opp => c649 opp u29 u30 u0 u2 u7
  have u51 : ¬ P 379 := fun opp => c595 opp arg9 u36 u0 u11 u1
  have u52 : ¬ P 375 := fun opp => c589 opp arg9 u36 u0 u11 u1
  have u53 : ¬ P 394 := fun opp => c618 opp arg9 u36 u0 u11 u1
  have u54 : ¬ P 390 := fun opp => c612 opp arg9 u36 u0 u11 u1
  have u55 : ¬ P 388 := fun opp => c609 opp arg9 u36 u0 u11 u1
  have u56 : ¬ P 386 := fun opp => c606 opp arg9 u36 u0 u11 u1
  have u57 : ¬ P 384 := fun opp => c603 opp arg9 u36 u0 u11 u1
  have u58 : ¬ P 382 := fun opp => c600 opp arg9 u36 u0 u11 u1
  have u59 : ¬ P 380 := fun opp => c597 opp arg9 u36 u0 u11 u1
  have u60 : ¬ P 378 := fun opp => c594 opp arg9 u36 u0 u11 u1
  have u61 : ¬ P 376 := fun opp => c591 opp arg9 u36 u0 u11 u1
  have u62 : ¬ P 377 := fun opp => c1062 opp arg0 u34
  have u63 : ¬ P 329 := fun opp => c1132 arg0 opp u6
  have u64 : ¬ P 381 := fun opp => c2461 opp arg0 u35 arg7
  have u65 : ¬ P 325 := fun opp => c2487 arg0 opp u7 u28
  have u66 : P 317 := Classical.byContradiction fun opp => c495 u26 u24 opp u23 u25 u22 arg1 u21 u20 u19 u65 u18 u9 u17 u63 u16 u8 u15 arg5 u27
  have u67 : ¬ P 397 := fun opp => c1006 opp u66 u36
  have u68 : P 405 := Classical.byContradiction fun opp => c619 u41 u49 u67 u48 u40 u47 arg2 u46 u31 u45 opp u44 u10 u43 arg4 u42 u32 u33 arg6 u50
  have u69 : ¬ P 385 := fun opp => c736 u68 opp
  have u70 : ¬ P 389 := fun opp => c986 u68 opp u11
  exact c588 u52 u61 u62 u60 u51 u59 u64 u58 u37 u57 u69 u56 u12 u55 u70 u54 u38 u39 arg3 u53

theorem deriveD3 (P : Nat → Prop)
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
    (hB2 : B2 P)
    (hB20 : B20 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB23 : B23 P)
    (hB24 : B24 P)
    (hB25 : B25 P)
    (hB27 : B27 P)
    (hB28 : B28 P)
    (hB29 : B29 P)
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
    (hB43 : B43 P)
    (hB45 : B45 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB51 : B51 P)
    (hB54 : B54 P)
    (hB55 : B55 P)
    (hB57 : B57 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB7 : B7 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    : D3 P := by
  have c3005 := r3005 P hD2.c3001 hB0.c39
  have c3006 := r3006 P hD2.c3001 c3005 hB27.c1247
  have c3007 := r3007 P hD2.c3001 c3005 hB28.c1266
  have c3008 := r3008 P hD2.c3003 hB1.c54
  have c3009 := r3009 P hD2.c3003 hB1.c55
  have c3010 := r3010 P hD2.c3003 c3009 hB20.c905
  have c3011 := r3011 P c3005 hD2.c2999 hB30.c1355
  have c3012 := r3012 P c3005 hD2.c2999 hB30.c1369
  have c3014 := r3014 P c3009 hD2.c3000 hB21.c984
  have c3015 := r3015 P hB0.c17 hB0.c13 hB0.c6 hB47.c2122 hB47.c2120 hB45.c2070 hB45.c2064 hB46.c2107 hB46.c2104 hB46.c2088 hB46.c2084 hB0.c5 hB0.c3 hB47.c2143 hB47.c2127 hB47.c2141 hB47.c2125 hB47.c2129 hB61.c2779 hB46.c2075 hB46.c2095 hB46.c2081 hB46.c2113 hB46.c2100 hB47.c2117 hB4.c185
  have c3016 := r3016 P hD1.c2944 c3008 c3009 hD2.c3003 hD2.c3000 hD2.c3001 c3014 hD1.c2943 c3005 hD2.c2999 c3011 c3012 hB0.c41 hD1.c2960 hB48.c2195 hB21.c960 hB1.c50 hB0.c17 hB0.c13 hB60.c2739 hD2.c2976 hB47.c2137 c3015 hB22.c1011 hB22.c1004 hB0.c6 hB57.c2569 hB22.c997 hB21.c976 hB21.c975 hB1.c52 hB0.c21 hB0.c20 hB0.c15 hB0.c5 hB0.c3 hB48.c2199 hB48.c2191 hB0.c1 hB0.c24 hB0.c11 hB0.c8 hB47.c2156 hB48.c2172 hB30.c1373 hB30.c1385 hB30.c1359 hB30.c1366 hB30.c1367 hB30.c1394 hB31.c1407 hB31.c1416 hB31.c1425 hB47.c2159 hB48.c2182 hB48.c2173 hB48.c2183 hD1.c2963 hB21.c985 hB22.c995 hB22.c996 hB22.c998 hB22.c1002 hB22.c1003 hB22.c1005 hB22.c1009 hB22.c1010 hB21.c982 hB21.c977 hB21.c983 hB15.c715 hB13.c619 hB30.c1388 hB31.c1410 hB31.c1427 hB30.c1352 hB30.c1390 hB31.c1412 hB31.c1430 hD2.c2970 hB10.c464
  have c3017 := r3017 P hD1.c2944 hD1.c2943 c3008 c3009 hD2.c3003 hD2.c3000 c3005 hD2.c3001 hD2.c2999 hB0.c17 hB0.c13 hB60.c2739 hB1.c52 hB0.c21 hB0.c20 hB0.c41 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB0.c24 hB0.c11 hB0.c8 hB0.c15 hD1.c2960 hD2.c2976 hB1.c50 c3016 hB0.c26 hB0.c28 hB15.c716
  have c3018 := r3018 P hB1.c52 hB42.c1903 hB0.c41 hB47.c2137 hB0.c17 hB0.c13 hB41.c1886 hB41.c1882 hB41.c1865 hB41.c1861 hB41.c1846 hB40.c1841 hB40.c1826 hB40.c1816 hB0.c21 hB0.c20 hB0.c6 hB0.c5 hB0.c3 hB47.c2143 hB47.c2127 hB0.c11 hB0.c8 hB47.c2141 hB47.c2125 hB46.c2084 hB46.c2088 hB46.c2104 hB46.c2107 hB45.c2064 hB45.c2070 hB47.c2120 hB47.c2122 c3017 hB0.c30 hD1.c2927 hB46.c2075 hB46.c2095 hB46.c2081 hB46.c2113 hB46.c2100 hB47.c2117 hB42.c1895 hB4.c185
  have c3019 := r3019 P hB0.c13 hB0.c11 hB0.c8 hB0.c6 hD1.c2927 hB34.c1549 hB34.c1558 hD1.c2932
  have c3020 := r3020 P c3009 hD2.c3003 hD2.c3001 hD2.c3000 hD2.c2999 c3005 c3008 hB0.c21 hB0.c20 hB0.c41 hB0.c17 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB0.c24 hB0.c11 hB0.c8 hB0.c15 hB1.c52 hB60.c2739 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB42.c1903 c3018 hB0.c29 hB1.c46 hB0.c28 c3019 hD1.c2960 hD2.c2976 hB1.c50 hD2.c2965
  have c3021 := r3021 P c3008 hD2.c3001 hD2.c2999 hB17.c783 hB0.c17 hB0.c13 hB0.c15 hB0.c6 hB32.c1484 hB0.c5 hB62.c2812 hB51.c2325 hB0.c24 hB0.c21 hB0.c41 hB0.c20 hB48.c2185 c3020 hB0.c36 hB0.c30 hB0.c35 hB33.c1504 hB33.c1518 hB33.c1506 hB33.c1530 hB33.c1520 hB34.c1532 hB0.c28 hB35.c1582 hB35.c1598 hB35.c1600 hB35.c1620 hB35.c1584 hB35.c1618 hB35.c1604 hB36.c1625 hD1.c2949 hD1.c2951 hB9.c425 hB9.c431 hB9.c413 hB9.c419 hD0.c2895 hD0.c2920 hB34.c1544
  have c3022 := r3022 P c3008 hD2.c3001 hD2.c2999 hB17.c783 hB0.c36 hB0.c30 hB0.c35 hB33.c1504 hB33.c1518 hB0.c16 hB0.c25 hB0.c28 hB35.c1582 hB35.c1598 hB35.c1604 hB0.c15 hB0.c23 hB33.c1506 hB33.c1530 hB36.c1625 hB32.c1484 hB0.c20 hB35.c1584 hB35.c1618 hB33.c1520 hB34.c1532 hB35.c1600 hB35.c1620 hD1.c2949 hD1.c2951 hB9.c425 hB9.c431 hB9.c413 hB9.c419 hD0.c2895 hD0.c2920 hB34.c1544
  have c3023 := r3023 P hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB47.c2143 hB47.c2127 hB0.c30 c3019 hB46.c2075 hB46.c2095 hB46.c2081 hB46.c2113 hB46.c2100 hB47.c2117 hB42.c1902 hB42.c1903 hB0.c44 hB46.c2084 hB46.c2104 hB47.c2120 hD1.c2954
  have c3024 := r3024 P c3008 hD2.c3003 hD2.c3000 hD2.c3004 hB22.c1034 hB22.c1029 hB22.c1033 hB22.c1023 hB22.c1026 hB23.c1047 hB23.c1059 hB23.c1069 hB23.c1039 hB23.c1044 hB23.c1045 hB23.c1050 hB23.c1056 hB23.c1057 hB23.c1061 hB23.c1066 hB23.c1067 hB13.c588
  have c3025 := r3025 P c3009 hD2.c3000 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c28 hB48.c2183 hB48.c2173 hB48.c2182 hB47.c2159 hB0.c15 hB48.c2172 hB47.c2156 hB47.c2117 hB46.c2100 hB46.c2113 hB46.c2081 hB54.c2435 hB46.c2095 hB46.c2075 hB48.c2199 hB48.c2191 hB47.c2143 hB47.c2127 hB46.c2084 hB46.c2104 hB47.c2120 hD1.c2954 hB47.c2128 hD1.c2963 hB21.c982 hD1.c2964
  have c3026 := r3026 P c3009 hD2.c3003 hD2.c3001 hD2.c3000 hD2.c2999 c3005 c3008 hB0.c13 hB0.c6 hB0.c5 hB51.c2325 c3022 hB1.c52 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB0.c21 hB0.c20 hB0.c41 hB47.c2137 c3023 hD1.c2960 hB1.c50 hB43.c1979 hB36.c1638 hB36.c1626 hB35.c1615 hB35.c1605 hB48.c2195 hB22.c1017 hB21.c960 hB0.c11 hB43.c1966 hB43.c1963 hB43.c1954 hB43.c1949 hB0.c15 hB43.c1938 hB42.c1933 hB42.c1922 hB42.c1915 hB48.c2185 hB0.c3 hB0.c1 hB0.c8 c3021 hB17.c783 hB0.c25 hB0.c28 hB54.c2456 hB36.c1641 hB37.c1667 hB36.c1643 hB37.c1669 hB34.c1572 hB35.c1580 hB35.c1595 c3024 c3025 hB1.c46 hD2.c2965 hB35.c1582 hB35.c1598 hB35.c1584 hB35.c1618 hB35.c1600 hB35.c1620 hD1.c2961 hB36.c1646 hB36.c1657 hB8.c371
  have c3027 := r3027 P hD1.c2943 c3009 hD2.c3000 c3005 hD2.c2999 c3014 c3011 c3012 hB0.c29 hB22.c1011 hB22.c1004 hB22.c997 hB21.c976 hB21.c975 hB31.c1430 hB31.c1412 hB30.c1390 hB30.c1352 hB0.c26 hB21.c985 hB22.c995 hB22.c996 hB22.c998 hB22.c1002 hB22.c1003 hB22.c1005 hB22.c1009 hB22.c1010 hB21.c982 hB21.c977 hB21.c983 hB30.c1373 hB30.c1385 hB30.c1359 hB30.c1366 hB30.c1367 hB30.c1394 hB31.c1407 hB31.c1416 hB31.c1425 hB30.c1388 hB31.c1410 hB31.c1427 hB13.c619 hB10.c464 hD2.c2970
  have c3028 := r3028 P hD1.c2944 hD1.c2943 c3008 c3009 hD2.c3003 hD2.c3000 c3005 hD2.c3001 hD2.c2999 hB0.c13 hB0.c6 hB0.c5 hB51.c2325 hB0.c41 c3022 hB1.c52 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB0.c21 hB0.c20 hB47.c2137 c3023 hD1.c2960 hB21.c960 hB1.c50 hB29.c1340 c3026 c3027 hB48.c2189 hB48.c2178 hB48.c2175 hB0.c15 hB48.c2166 hB48.c2162 hB47.c2152 hB47.c2147 hB0.c29 hB43.c1979 hB48.c2195 hB22.c1017 hB0.c11 hB43.c1966 hB43.c1963 hB43.c1954 hB43.c1949 hB43.c1938 hB42.c1933 hB42.c1922 hB42.c1915 hB48.c2185 hB0.c3 hB48.c2199 hB48.c2191 hB0.c1 hB48.c2198 hB48.c2190 hB0.c8 c3021 hB47.c2156 hB48.c2172 hB47.c2159 hB48.c2182 hB48.c2173 hB48.c2183 hB3.c154 hB22.c1020 hB43.c1973 c3024 hD1.c2961 hB0.c24 hB15.c718
  have c3029 := r3029 P hD1.c2944 hD1.c2943 c3008 c3009 hD2.c3003 hD2.c3000 c3005 hD2.c3001 hD2.c2999 c3028 hB0.c27 hB0.c13 hB0.c6 hB0.c5 hB51.c2325 hB0.c41 c3022 hB1.c52 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB0.c21 hB0.c20 hB47.c2137 c3023 hD1.c2960 hB21.c960 hB1.c50 hB29.c1340 c3026 c3027 hB0.c29 hB0.c3 hB0.c1 hB0.c11 hB0.c8 hB0.c15 c3021 hB0.c24 hB15.c719
  have c3030 := r3030 P c3009 c3022 hB1.c52 hB0.c13 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB0.c6 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB0.c5 hB51.c2325 hB0.c21 hB0.c41 hB0.c20 hB47.c2137 c3023 hD1.c2960 hB23.c1075 hB22.c1017 c3026 hB0.c29 hB24.c1097 hB24.c1088 hB24.c1094 hB24.c1095 c3029 hB24.c1086 hB24.c1112 hB24.c1083 hB25.c1128 hB25.c1139 hB25.c1130 hB25.c1136 hB24.c1101 hB24.c1110 hB24.c1115 hB25.c1126 hB25.c1137 hB24.c1109 hB24.c1125 c3024 hB12.c557 hB22.c1019
  have c3031 := r3031 P c3009 c3030 hB0.c16 hB0.c30 hD1.c2960 hB0.c19 hB0.c7 hB0.c2 hB0.c1 hB51.c2326 hB51.c2325 hB23.c1075 hB22.c1017 hB0.c29 hB24.c1095 hB24.c1094 hB24.c1088 c3022 hB24.c1097 hB1.c52 hB24.c1086 hB24.c1112 hB24.c1083 hB25.c1128 hB25.c1139 hB25.c1130 hB25.c1136 hB24.c1101 hB24.c1110 hB24.c1115 hB25.c1126 hB25.c1137 hB24.c1109 hB24.c1125 c3024 hB12.c557 hB22.c1019
  have c3032 := r3032 P hD2.c2999 hD2.c3001 c3005 hD2.c3000 hD2.c3003 c3009 c3008 hD1.c2943 hD1.c2944 hB16.c721 hB15.c720
  have c3034 := r3034 P c3009 hD1.c2943 hD2.c2999 c3005 c3011 c3012 hB0.c19 hB0.c7 hB0.c2 hB0.c1 hB51.c2326 c3030 hB0.c16 hB0.c30 hD1.c2960 hB21.c960 hB1.c50 hB51.c2325 hB0.c21 hB29.c1340 c3027 hB37.c1671 hB31.c1430 hB31.c1412 hB30.c1390 hB30.c1352 hB0.c29 c3021 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB37.c1695 hB0.c14 hB30.c1373 hB30.c1385 hB30.c1359 hB30.c1366 hB30.c1367 hB30.c1394 hB31.c1407 hB31.c1416 hB31.c1425 hB30.c1388 hB31.c1410 hB31.c1427 hB37.c1687 hB37.c1690 hB37.c1698 hB37.c1702 hB37.c1693 hB37.c1704 hB38.c1712 hB38.c1717 hB38.c1718 hB38.c1724 hB38.c1729 hB38.c1730 hB10.c464 hB7.c340 hB29.c1347
  have c3035 := r3035 P c3030 hB0.c16 hB0.c30 hD1.c2960 hB1.c50 hB0.c29 c3022 hB1.c52 c3021 hB0.c19 hB21.c960 hB0.c7 hB0.c2 hB0.c1 hB51.c2326 hB51.c2325 hB0.c21 hB0.c9 hB29.c1340 c3027 c3031 hB0.c24 hB0.c12 c3034 hB0.c6 hB0.c27 c3032
  have c3036 := r3036 P hB51.c2325 hB0.c4 hB51.c2326 hB0.c9 hB2.c104
  have c3037 := r3037 P c3035 hB0.c41 c3036
  have c3038 := r3038 P hD2.c3000 c3008 c3009 hD2.c3001 c3005 hD1.c2944 hD2.c2999 hD1.c2943 c3006 c3007 c3014 hD2.c3003 hD2.c3004 hB0.c27 hB0.c35 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB0.c28 hB0.c42 hB1.c46 hB22.c997 hB21.c976 hB21.c975 hB0.c45 hB1.c50 hB0.c43 hB23.c1047 hB22.c1026 hB22.c1023 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB13.c595 hB13.c589 hB13.c618 hB13.c612 hB13.c609 hB13.c606 hB13.c603 hB13.c600 hB13.c597 hB13.c594 hB13.c591 hB23.c1062 hB25.c1132 hB54.c2461 hB55.c2487 hB10.c495 hB22.c1006 hB13.c619 hB16.c736 hB21.c986 hB13.c588
  exact ⟨c3005, c3006, c3007, c3008, c3009, c3010, c3011, c3012, c3014, c3015, c3016, c3017, c3018, c3019, c3020, c3021, c3022, c3023, c3024, c3025, c3026, c3027, c3028, c3029, c3030, c3031, c3032, c3034, c3035, c3036, c3037, c3038⟩
end E827Upper.Ordinary.RUP
