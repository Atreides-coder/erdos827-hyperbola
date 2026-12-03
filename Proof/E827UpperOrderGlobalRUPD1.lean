module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r2926 (P : Nat → Prop)
    (c36 : C36 P)
    (c47 : C47 P)
    (c1084 : C1084 P)
    (c1096 : C1096 P)
    (c1098 : C1098 P)
    (c1113 : C1113 P)
    (c30 : C30 P)
    (c1504 : C1504 P)
    (c1518 : C1518 P)
    (c1520 : C1520 P)
    (c1532 : C1532 P)
    (c44 : C44 P)
    (c1127 : C1127 P)
    (c1138 : C1138 P)
    (c1073 : C1073 P)
    (c1082 : C1082 P)
    (c1087 : C1087 P)
    (c1093 : C1093 P)
    (c1140 : C1140 P)
    (c1129 : C1129 P)
    (c25 : C25 P)
    (c1541 : C1541 P)
    (c1564 : C1564 P)
    (c1487 : C1487 P)
    (c1502 : C1502 P)
    (c1509 : C1509 P)
    (c1515 : C1515 P)
    (c1543 : C1543 P)
    (c1566 : C1566 P)
    (c1111 : C1111 P)
    (c1100 : C1100 P)
    (c1108 : C1108 P)
    (c1506 : C1506 P)
    (c1530 : C1530 P)
    (c1522 : C1522 P)
    (c1527 : C1527 P)
    (c1534 : C1534 P)
    (c1538 : C1538 P)
    (c402 : C402 P)
    (c750 : C750 P)
    (c751 : C751 P)
    (c1085 : C1085 P)
    (c1114 : C1114 P)
    (c1119 : C1119 P)
    (c557 : C557 P)
    : C2926 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 17 := fun opp => c36 opp arg0
  have u1 : ¬ P 24 := fun opp => c47 opp arg0
  have u2 : ¬ P 372 := fun opp => c1084 opp u1 arg0
  have u3 : ¬ P 368 := fun opp => c1096 opp u1 arg0
  have u4 : ¬ P 367 := fun opp => c1098 opp arg2 arg0
  have u5 : ¬ P 363 := fun opp => c1113 opp arg2 arg0
  have u6 : ¬ P 14 := fun opp => c30 opp u0
  have u7 : ¬ P 272 := fun opp => c1504 opp u6 u0
  have u8 : ¬ P 268 := fun opp => c1518 opp u6 u0
  have u9 : ¬ P 267 := fun opp => c1520 opp arg1 u0
  have u10 : ¬ P 263 := fun opp => c1532 opp arg1 u0
  have u11 : ¬ P 22 := fun opp => c44 opp u1
  have u12 : ¬ P 360 := fun opp => c1127 opp u11 u1
  have u13 : ¬ P 356 := fun opp => c1138 opp u11 u1
  have u14 : ¬ P 374 := fun opp => c1073 opp arg4 u1
  have u15 : ¬ P 373 := fun opp => c1082 opp arg4 u1
  have u16 : ¬ P 370 := fun opp => c1087 opp arg4 u1
  have u17 : ¬ P 369 := fun opp => c1093 opp arg4 u1
  have u18 : ¬ P 355 := fun opp => c1140 opp arg2 u1
  have u19 : ¬ P 359 := fun opp => c1129 opp arg2 u1
  have u20 : ¬ P 12 := fun opp => c25 opp u6
  have u21 : ¬ P 260 := fun opp => c1541 opp u20 u6
  have u22 : ¬ P 256 := fun opp => c1564 opp u20 u6
  have u23 : ¬ P 274 := fun opp => c1487 opp arg4 u6
  have u24 : ¬ P 273 := fun opp => c1502 opp arg4 u6
  have u25 : ¬ P 270 := fun opp => c1509 opp arg4 u6
  have u26 : ¬ P 269 := fun opp => c1515 opp arg4 u6
  have u27 : ¬ P 259 := fun opp => c1543 opp arg1 u6
  have u28 : ¬ P 255 := fun opp => c1566 opp arg1 u6
  have u29 : ¬ P 364 := fun opp => c1111 opp u11 arg0
  have u30 : ¬ P 366 := fun opp => c1100 opp arg4 u11
  have u31 : ¬ P 365 := fun opp => c1108 opp arg4 u11
  have u32 : ¬ P 271 := fun opp => c1506 opp u20 u0
  have u33 : ¬ P 264 := fun opp => c1530 opp u20 u0
  have u34 : ¬ P 266 := fun opp => c1522 opp arg4 u20
  have u35 : ¬ P 265 := fun opp => c1527 opp arg4 u20
  have u36 : ¬ P 262 := fun opp => c1534 opp arg4 u20
  have u37 : ¬ P 261 := fun opp => c1538 opp arg4 u20
  have u38 : P 258 := Classical.byContradiction fun opp => c402 u28 u22 arg3 opp u27 u21 u37 u36 u10 u33 u35 u34 u9 u8 u26 u25 u32 u7 u24 u23
  have u39 : ¬ P 358 := fun opp => c750 opp u38
  have u40 : ¬ P 357 := fun opp => c751 opp u38
  have u41 : ¬ P 371 := fun opp => c1085 opp u38 arg0
  have u42 : ¬ P 362 := fun opp => c1114 opp u38 arg2
  have u43 : ¬ P 361 := fun opp => c1119 opp u38 arg2
  exact c557 u18 u13 u40 u39 u19 u12 u43 u42 u5 u29 u31 u30 u4 u3 u17 u16 u41 u2 u15 u14

private theorem r2927 (P : Nat → Prop)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c1859 : C1859 P)
    (c1879 : C1879 P)
    (c1838 : C1838 P)
    (c1872 : C1872 P)
    (c1831 : C1831 P)
    (c1853 : C1853 P)
    (c278 : C278 P)
    : C2927 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u0 : ¬ P 175 := fun opp => c1910 opp arg13 arg5
  have u1 : ¬ P 179 := fun opp => c1892 opp arg13 arg5
  have u2 : ¬ P 176 := fun opp => c1908 opp arg12 arg5
  have u3 : ¬ P 180 := fun opp => c1890 opp arg12 arg5
  have u4 : ¬ P 187 := fun opp => c1859 opp arg13 arg0
  have u5 : ¬ P 183 := fun opp => c1879 opp arg13 arg0
  have u6 : ¬ P 191 := fun opp => c1838 opp arg12 arg0
  have u7 : ¬ P 184 := fun opp => c1872 opp arg12 arg0
  have u8 : ¬ P 192 := fun opp => c1831 opp arg5 arg0
  have u9 : ¬ P 188 := fun opp => c1853 opp arg5 arg0
  exact c278 u0 u2 arg6 arg7 u1 u3 arg8 arg9 u5 u7 arg10 arg11 u4 u9 arg1 arg2 u6 u8 arg3 arg4

private theorem r2928 (P : Nat → Prop)
    (c53 : C53 P)
    (c55 : C55 P)
    (c926 : C926 P)
    (c885 : C885 P)
    (c905 : C905 P)
    (c955 : C955 P)
    (c944 : C944 P)
    (c2536 : C2536 P)
    (c495 : C495 P)
    (c862 : C862 P)
    (c874 : C874 P)
    (c650 : C650 P)
    : C2928 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg32 arg33
  have u0 : P 28 := Classical.byContradiction fun opp => c53 arg33 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c55 u0 opp
  have u2 : ¬ P 423 := fun opp => c926 opp u1 arg33
  have u3 : ¬ P 431 := fun opp => c885 opp u1 arg33
  have u4 : ¬ P 427 := fun opp => c905 opp u1 u0
  have u5 : ¬ P 415 := fun opp => c955 opp u0 arg33
  have u6 : ¬ P 419 := fun opp => c944 opp u0 arg33
  have u7 : ¬ P 334 := fun opp => c2536 opp arg33 arg19 arg0
  have u8 : P 333 := Classical.byContradiction fun opp => c495 arg4 arg10 arg11 arg12 arg5 arg13 arg14 arg15 arg1 arg16 arg17 arg18 arg2 arg6 arg7 arg8 arg3 arg9 opp u7
  have u9 : ¬ P 434 := fun opp => c862 opp u8 arg0
  have u10 : ¬ P 433 := fun opp => c874 opp u8 arg0
  exact c650 u5 arg24 arg25 arg26 u6 arg27 arg28 arg29 u2 arg30 arg31 arg32 u4 arg20 arg21 arg22 u3 arg23 u10 u9

private theorem r2929 (P : Nat → Prop)
    (c861 : C861 P)
    (c873 : C873 P)
    (c650 : C650 P)
    : C2929 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19
  have u0 : ¬ P 434 := fun opp => c861 opp arg0 arg1
  have u1 : ¬ P 433 := fun opp => c873 opp arg0 arg1
  exact c650 arg5 arg11 arg12 arg13 arg9 arg14 arg15 arg16 arg2 arg17 arg18 arg19 arg4 arg6 arg7 arg8 arg3 arg10 u1 u0

private theorem r2930 (P : Nat → Prop)
    (c53 : C53 P)
    (c55 : C55 P)
    (c926 : C926 P)
    (c885 : C885 P)
    (c905 : C905 P)
    (c955 : C955 P)
    (c944 : C944 P)
    (c882 : C882 P)
    (c37 : C37 P)
    (c1270 : C1270 P)
    (c1284 : C1284 P)
    (c1286 : C1286 P)
    (c1292 : C1292 P)
    (c1306 : C1306 P)
    (c1308 : C1308 P)
    (c1314 : C1314 P)
    (c1328 : C1328 P)
    (c1331 : C1331 P)
    (c1244 : C1244 P)
    (c39 : C39 P)
    (c1251 : C1251 P)
    (c1263 : C1263 P)
    (c1264 : C1264 P)
    (c1310 : C1310 P)
    (c1334 : C1334 P)
    (c1247 : C1247 P)
    (c1266 : C1266 P)
    (c1288 : C1288 P)
    (c2928 : C2928 P)
    (c2929 : C2929 P)
    (c495 : C495 P)
    (c860 : C860 P)
    (c872 : C872 P)
    (c650 : C650 P)
    : C2930 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16
  have u0 : P 28 := Classical.byContradiction fun opp => c53 arg14 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c55 u0 opp
  have u2 : ¬ P 423 := fun opp => c926 opp u1 arg14
  have u3 : ¬ P 431 := fun opp => c885 opp u1 arg14
  have u4 : ¬ P 427 := fun opp => c905 opp u1 u0
  have u5 : ¬ P 415 := fun opp => c955 opp u0 arg14
  have u6 : ¬ P 419 := fun opp => c944 opp u0 arg14
  have u7 : ¬ P 432 := fun opp => c882 opp arg16 arg14
  have u8 : P 18 := Classical.byContradiction fun opp => c37 arg0 opp
  have u9 : ¬ P 326 := fun opp => c1270 opp arg0 arg15
  have u10 : ¬ P 325 := fun opp => c1284 opp arg0 arg15
  have u11 : ¬ P 324 := fun opp => c1286 opp arg0 arg15
  have u12 : ¬ P 322 := fun opp => c1292 opp arg0 arg15
  have u13 : ¬ P 321 := fun opp => c1306 opp arg0 arg15
  have u14 : ¬ P 320 := fun opp => c1308 opp arg0 arg15
  have u15 : ¬ P 318 := fun opp => c1314 opp arg0 arg15
  have u16 : ¬ P 317 := fun opp => c1328 opp arg0 arg15
  have u17 : ¬ P 316 := fun opp => c1331 opp arg0 arg15
  have u18 : ¬ P 332 := fun opp => c1244 opp arg16 arg0
  have u19 : P 19 := Classical.byContradiction fun opp => c39 u8 opp
  have u20 : ¬ P 330 := fun opp => c1251 opp u8 arg15
  have u21 : ¬ P 329 := fun opp => c1263 opp u8 arg15
  have u22 : ¬ P 328 := fun opp => c1264 opp u8 arg15
  have u23 : ¬ P 319 := fun opp => c1310 opp u8 arg0
  have u24 : ¬ P 315 := fun opp => c1334 opp u8 arg0
  have u25 : ¬ P 331 := fun opp => c1247 opp u19 u8
  have u26 : ¬ P 327 := fun opp => c1266 opp u19 u8
  have u27 : ¬ P 323 := fun opp => c1288 opp u19 arg0
  have u28 : P 9 := Classical.byContradiction fun opp => c2928 opp u27 u26 u25 u24 u23 u22 u21 u20 u18 u17 u16 u15 u14 u13 u12 u11 u10 u9 arg1 arg2 arg3 arg4 u7 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14
  have u29 : ¬ P 333 := fun opp => c2929 opp u28 u2 u3 u4 u5 arg2 arg3 arg4 u6 u7 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u30 : P 334 := Classical.byContradiction fun opp => c495 u24 u17 u16 u15 u23 u14 u13 u12 u27 u11 u10 u9 u26 u22 u21 u20 u25 u18 u29 opp
  have u31 : ¬ P 434 := fun opp => c860 opp u30 u28
  have u32 : ¬ P 433 := fun opp => c872 opp u30 u28
  exact c650 u5 arg5 arg6 arg7 u6 arg8 arg9 arg10 u2 arg11 arg12 arg13 u4 arg2 arg3 arg4 u3 u7 u32 u31

private theorem r2932 (P : Nat → Prop)
    (c30 : C30 P)
    (c1504 : C1504 P)
    (c1518 : C1518 P)
    (c1520 : C1520 P)
    (c1532 : C1532 P)
    (c25 : C25 P)
    (c1541 : C1541 P)
    (c1564 : C1564 P)
    (c1487 : C1487 P)
    (c1502 : C1502 P)
    (c1509 : C1509 P)
    (c1515 : C1515 P)
    (c1543 : C1543 P)
    (c1566 : C1566 P)
    (c1522 : C1522 P)
    (c1527 : C1527 P)
    (c1534 : C1534 P)
    (c1538 : C1538 P)
    (c1506 : C1506 P)
    (c1530 : C1530 P)
    (c402 : C402 P)
    : C2932 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 14 := fun opp => c30 opp arg0
  have u1 : ¬ P 272 := fun opp => c1504 opp u0 arg0
  have u2 : ¬ P 268 := fun opp => c1518 opp u0 arg0
  have u3 : ¬ P 267 := fun opp => c1520 opp arg2 arg0
  have u4 : ¬ P 263 := fun opp => c1532 opp arg2 arg0
  have u5 : ¬ P 12 := fun opp => c25 opp u0
  have u6 : ¬ P 260 := fun opp => c1541 opp u5 u0
  have u7 : ¬ P 256 := fun opp => c1564 opp u5 u0
  have u8 : ¬ P 274 := fun opp => c1487 opp arg4 u0
  have u9 : ¬ P 273 := fun opp => c1502 opp arg4 u0
  have u10 : ¬ P 270 := fun opp => c1509 opp arg4 u0
  have u11 : ¬ P 269 := fun opp => c1515 opp arg4 u0
  have u12 : ¬ P 259 := fun opp => c1543 opp arg2 u0
  have u13 : ¬ P 255 := fun opp => c1566 opp arg2 u0
  have u14 : ¬ P 266 := fun opp => c1522 opp arg4 u5
  have u15 : ¬ P 265 := fun opp => c1527 opp arg4 u5
  have u16 : ¬ P 262 := fun opp => c1534 opp arg4 u5
  have u17 : ¬ P 261 := fun opp => c1538 opp arg4 u5
  have u18 : ¬ P 271 := fun opp => c1506 opp u5 arg0
  have u19 : ¬ P 264 := fun opp => c1530 opp u5 arg0
  exact c402 u13 u7 arg3 arg1 u12 u6 u17 u16 u4 u19 u15 u14 u3 u2 u11 u10 u18 u1 u9 u8

private theorem r2933 (P : Nat → Prop)
    (c53 : C53 P)
    (c55 : C55 P)
    (c926 : C926 P)
    (c885 : C885 P)
    (c905 : C905 P)
    (c955 : C955 P)
    (c944 : C944 P)
    (c882 : C882 P)
    (c37 : C37 P)
    (c1270 : C1270 P)
    (c1284 : C1284 P)
    (c1286 : C1286 P)
    (c1292 : C1292 P)
    (c1306 : C1306 P)
    (c1308 : C1308 P)
    (c1314 : C1314 P)
    (c1328 : C1328 P)
    (c1331 : C1331 P)
    (c1244 : C1244 P)
    (c2930 : C2930 P)
    (c39 : C39 P)
    (c1251 : C1251 P)
    (c1263 : C1263 P)
    (c1264 : C1264 P)
    (c1310 : C1310 P)
    (c1334 : C1334 P)
    (c13 : C13 P)
    (c1247 : C1247 P)
    (c1266 : C1266 P)
    (c1288 : C1288 P)
    (c17 : C17 P)
    (c2929 : C2929 P)
    (c495 : C495 P)
    (c860 : C860 P)
    (c872 : C872 P)
    (c650 : C650 P)
    : C2933 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u0 : P 28 := Classical.byContradiction fun opp => c53 arg13 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c55 u0 opp
  have u2 : ¬ P 423 := fun opp => c926 opp u1 arg13
  have u3 : ¬ P 431 := fun opp => c885 opp u1 arg13
  have u4 : ¬ P 427 := fun opp => c905 opp u1 u0
  have u5 : ¬ P 415 := fun opp => c955 opp u0 arg13
  have u6 : ¬ P 419 := fun opp => c944 opp u0 arg13
  have u7 : ¬ P 432 := fun opp => c882 opp arg15 arg13
  have u8 : P 18 := Classical.byContradiction fun opp => c37 arg0 opp
  have u9 : ¬ P 326 := fun opp => c1270 opp arg0 arg14
  have u10 : ¬ P 325 := fun opp => c1284 opp arg0 arg14
  have u11 : ¬ P 324 := fun opp => c1286 opp arg0 arg14
  have u12 : ¬ P 322 := fun opp => c1292 opp arg0 arg14
  have u13 : ¬ P 321 := fun opp => c1306 opp arg0 arg14
  have u14 : ¬ P 320 := fun opp => c1308 opp arg0 arg14
  have u15 : ¬ P 318 := fun opp => c1314 opp arg0 arg14
  have u16 : ¬ P 317 := fun opp => c1328 opp arg0 arg14
  have u17 : ¬ P 316 := fun opp => c1331 opp arg0 arg14
  have u18 : ¬ P 332 := fun opp => c1244 opp arg15 arg0
  have u19 : P 6 := Classical.byContradiction fun opp => c2930 arg0 opp arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u20 : P 19 := Classical.byContradiction fun opp => c39 u8 opp
  have u21 : ¬ P 330 := fun opp => c1251 opp u8 arg14
  have u22 : ¬ P 329 := fun opp => c1263 opp u8 arg14
  have u23 : ¬ P 328 := fun opp => c1264 opp u8 arg14
  have u24 : ¬ P 319 := fun opp => c1310 opp u8 arg0
  have u25 : ¬ P 315 := fun opp => c1334 opp u8 arg0
  have u26 : P 8 := Classical.byContradiction fun opp => c13 u19 opp
  have u27 : ¬ P 331 := fun opp => c1247 opp u20 u8
  have u28 : ¬ P 327 := fun opp => c1266 opp u20 u8
  have u29 : ¬ P 323 := fun opp => c1288 opp u20 arg0
  have u30 : P 9 := Classical.byContradiction fun opp => c17 u26 opp
  have u31 : ¬ P 333 := fun opp => c2929 opp u30 u2 u3 u4 u5 arg1 arg2 arg3 u6 u7 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u32 : P 334 := Classical.byContradiction fun opp => c495 u25 u17 u16 u15 u24 u14 u13 u12 u29 u11 u10 u9 u28 u23 u22 u21 u27 u18 u31 opp
  have u33 : ¬ P 434 := fun opp => c860 opp u32 u30
  have u34 : ¬ P 433 := fun opp => c872 opp u32 u30
  exact c650 u5 arg4 arg5 arg6 u6 arg7 arg8 arg9 u2 arg10 arg11 arg12 u4 arg1 arg2 arg3 u3 u7 u34 u33

private theorem r2936 (P : Nat → Prop)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c15 : C15 P)
    (c37 : C37 P)
    (c35 : C35 P)
    (c55 : C55 P)
    (c53 : C53 P)
    (c2653 : C2653 P)
    (c2890 : C2890 P)
    : C2936 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 19 := fun opp => c40 opp arg3
  have u1 : ¬ P 18 := fun opp => c39 opp u0
  have u2 : ¬ P 15 := fun opp => c33 opp u1
  have u3 : ¬ P 9 := fun opp => c18 opp u2
  have u4 : ¬ P 8 := fun opp => c17 opp u3
  have u5 : ¬ P 7 := fun opp => c15 opp u4
  have u6 : ¬ P 17 := fun opp => c37 opp u1
  have u7 : ¬ P 16 := fun opp => c35 opp u6
  have u8 : ¬ P 28 := fun opp => c55 opp arg3
  have u9 : ¬ P 27 := fun opp => c53 opp u8
  have u10 : ¬ P 58 := fun opp => c2653 arg0 opp u5 u7
  exact c2890 arg0 arg1 arg2 u10 u9

private theorem r2937 (P : Nat → Prop)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c31 : C31 P)
    (c28 : C28 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c15 : C15 P)
    (c55 : C55 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c46 : C46 P)
    (c183 : C183 P)
    (c177 : C177 P)
    (c171 : C171 P)
    (c165 : C165 P)
    (c159 : C159 P)
    (c37 : C37 P)
    (c35 : C35 P)
    (c11 : C11 P)
    (c53 : C53 P)
    (c51 : C51 P)
    (c8 : C8 P)
    (c252 : C252 P)
    (c1987 : C1987 P)
    (c1971 : C1971 P)
    (c1960 : C1960 P)
    (c1946 : C1946 P)
    (c276 : C276 P)
    (c270 : C270 P)
    (c264 : C264 P)
    (c258 : C258 P)
    (c162 : C162 P)
    (c156 : C156 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c1958 : C1958 P)
    (c1928 : C1928 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1943 : C1943 P)
    (c1925 : C1925 P)
    (c1985 : C1985 P)
    (c1969 : C1969 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c822 : C822 P)
    (c1932 : C1932 P)
    (c1947 : C1947 P)
    (c2146 : C2146 P)
    (c2174 : C2174 P)
    (c2184 : C2184 P)
    (c2723 : C2723 P)
    (c154 : C154 P)
    (c1973 : C1973 P)
    (c2736 : C2736 P)
    (c247 : C247 P)
    : C2937 P := by
  intro arg0 arg1
  have u0 : ¬ P 19 := fun opp => c40 opp arg1
  have u1 : ¬ P 18 := fun opp => c39 opp u0
  have u2 : ¬ P 15 := fun opp => c33 opp u1
  have u3 : ¬ P 14 := fun opp => c31 opp u2
  have u4 : ¬ P 13 := fun opp => c28 opp u3
  have u5 : ¬ P 9 := fun opp => c18 opp u2
  have u6 : ¬ P 8 := fun opp => c17 opp u5
  have u7 : ¬ P 6 := fun opp => c13 opp u6
  have u8 : ¬ P 3 := fun opp => c6 opp u7
  have u9 : ¬ P 2 := fun opp => c5 opp u8
  have u10 : ¬ P 1 := fun opp => c3 opp u9
  have u11 : ¬ P 103 := fun opp => c2183 opp u10 u4
  have u12 : ¬ P 107 := fun opp => c2173 opp u10 u4
  have u13 : ¬ P 7 := fun opp => c15 opp u6
  have u14 : ¬ P 28 := fun opp => c55 opp arg1
  have u15 : ¬ P 25 := fun opp => c49 opp u14
  have u16 : ¬ P 24 := fun opp => c48 opp u15
  have u17 : ¬ P 23 := fun opp => c46 opp u16
  have u18 : ¬ P 113 := fun opp => c183 opp u10 u9 u13 u4 u17
  have u19 : ¬ P 109 := fun opp => c177 opp u10 u9 u13 u4 u17
  have u20 : ¬ P 105 := fun opp => c171 opp u10 u9 u13 u4 u17
  have u21 : ¬ P 101 := fun opp => c165 opp u10 u9 u13 u4 u17
  have u22 : ¬ P 97 := fun opp => c159 opp u10 u9 u13 u4 u17
  have u23 : ¬ P 17 := fun opp => c37 opp u1
  have u24 : ¬ P 16 := fun opp => c35 opp u23
  have u25 : ¬ P 5 := fun opp => c11 opp u7
  have u26 : ¬ P 27 := fun opp => c53 opp u14
  have u27 : ¬ P 26 := fun opp => c51 opp u26
  have u28 : ¬ P 4 := fun opp => c8 opp u25
  have u29 : ¬ P 157 := fun opp => c252 opp u28 u25 u13 u24 u27
  have u30 : ¬ P 155 := fun opp => c1987 opp u28 u13
  have u31 : ¬ P 159 := fun opp => c1971 opp u28 u13
  have u32 : ¬ P 163 := fun opp => c1960 opp u28 u24
  have u33 : ¬ P 167 := fun opp => c1946 opp u28 u24
  have u34 : ¬ P 173 := fun opp => c276 opp u28 u25 u13 u24 u27
  have u35 : ¬ P 169 := fun opp => c270 opp u28 u25 u13 u24 u27
  have u36 : ¬ P 165 := fun opp => c264 opp u28 u25 u13 u24 u27
  have u37 : ¬ P 161 := fun opp => c258 opp u28 u25 u13 u24 u27
  have u38 : ¬ P 99 := fun opp => c162 opp u10 u9 u13 u4 u17
  have u39 : ¬ P 95 := fun opp => c156 opp u10 u9 u13 u4 u17
  have u40 : ¬ P 96 := fun opp => c2198 opp u9 u13
  have u41 : ¬ P 100 := fun opp => c2190 opp u9 u13
  have u42 : ¬ P 104 := fun opp => c2182 opp u9 u4
  have u43 : ¬ P 111 := fun opp => c2159 opp u9 u4
  have u44 : ¬ P 164 := fun opp => c1958 opp u25 u24
  have u45 : ¬ P 171 := fun opp => c1928 opp u25 u24
  have u46 : ¬ P 12 := fun opp => c25 opp u3
  have u47 : ¬ P 11 := fun opp => c23 opp u46
  have u48 : ¬ P 10 := fun opp => c20 opp u47
  have u49 : ¬ P 168 := fun opp => c1943 opp u13 u24
  have u50 : ¬ P 172 := fun opp => c1925 opp u13 u24
  have u51 : ¬ P 156 := fun opp => c1985 opp u25 u13
  have u52 : ¬ P 160 := fun opp => c1969 opp u25 u13
  have u53 : ¬ P 22 := fun opp => c44 opp u16
  have u54 : ¬ P 21 := fun opp => c43 opp u53
  have u55 : ¬ P 20 := fun opp => c41 opp u54
  have u56 : ¬ P 108 := fun opp => c2172 opp u13 u4
  have u57 : ¬ P 112 := fun opp => c2156 opp u13 u4
  have u58 : ¬ P 110 := fun opp => c822 opp arg0
  have u59 : ¬ P 170 := fun opp => c1932 opp arg0 u55
  have u60 : ¬ P 166 := fun opp => c1947 opp arg0 u55
  have u61 : ¬ P 114 := fun opp => c2146 opp arg0 u17
  have u62 : ¬ P 106 := fun opp => c2174 opp arg0 u4
  have u63 : ¬ P 102 := fun opp => c2184 opp arg0 u13
  have u64 : ¬ P 174 := fun opp => c2723 opp arg0 u54 u17
  have u65 : P 98 := Classical.byContradiction fun opp => c154 u39 u40 u22 opp u38 u41 u21 u63 u11 u42 u20 u62 u12 u56 u19 u58 u43 u57 u18 u61
  have u66 : ¬ P 158 := fun opp => c1973 opp u65 u48
  have u67 : ¬ P 162 := fun opp => c2736 opp u65 u28 u48
  exact c247 u30 u51 u29 u66 u31 u52 u37 u67 u32 u44 u36 u60 u33 u49 u35 u59 u45 u50 u34 u64

private theorem r2938 (P : Nat → Prop)
    (c56 : C56 P)
    (c55 : C55 P)
    (c53 : C53 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c44 : C44 P)
    (c59 : C59 P)
    (c58 : C58 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c562 : C562 P)
    (c574 : C574 P)
    (c580 : C580 P)
    (c583 : C583 P)
    (c1114 : C1114 P)
    (c568 : C568 P)
    (c586 : C586 P)
    (c750 : C750 P)
    (c2924 : C2924 P)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c31 : C31 P)
    (c28 : C28 P)
    (c37 : C37 P)
    (c35 : C35 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c1641 : C1641 P)
    (c1667 : C1667 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c20 : C20 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c57 : C57 P)
    (c376 : C376 P)
    (c382 : C382 P)
    (c388 : C388 P)
    (c394 : C394 P)
    (c400 : C400 P)
    (c1643 : C1643 P)
    (c1669 : C1669 P)
    (c1545 : C1545 P)
    (c2922 : C2922 P)
    (c2916 : C2916 P)
    (c2895 : C2895 P)
    (c2937 : C2937 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c15 : C15 P)
    (c2918 : C2918 P)
    (c2936 : C2936 P)
    (c92 : C92 P)
    (c1588 : C1588 P)
    (c2666 : C2666 P)
    (c371 : C371 P)
    : C2938 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 29 := fun opp => c56 opp arg2
  have u1 : ¬ P 28 := fun opp => c55 opp u0
  have u2 : ¬ P 27 := fun opp => c53 opp u1
  have u3 : ¬ P 25 := fun opp => c49 opp u1
  have u4 : ¬ P 24 := fun opp => c48 opp u3
  have u5 : ¬ P 22 := fun opp => c44 opp u4
  have u6 : ¬ P 32 := fun opp => c59 opp arg2
  have u7 : ¬ P 31 := fun opp => c58 opp u6
  have u8 : ¬ P 21 := fun opp => c43 opp u5
  have u9 : ¬ P 20 := fun opp => c41 opp u8
  have u10 : ¬ P 357 := fun opp => c562 opp u9 u5 u4 u2 u7
  have u11 : ¬ P 365 := fun opp => c574 opp u9 u5 u4 u2 u7
  have u12 : ¬ P 369 := fun opp => c580 opp u9 u5 u4 u2 u7
  have u13 : ¬ P 371 := fun opp => c583 opp u9 u5 u4 u2 u7
  have u14 : ¬ P 362 := fun opp => c1114 opp arg1 u9
  have u15 : ¬ P 361 := fun opp => c568 opp u9 u5 u4 u2 u7
  have u16 : ¬ P 373 := fun opp => c586 opp u9 u5 u4 u2 u7
  have u17 : ¬ P 358 := fun opp => c750 opp arg1
  have u18 : ¬ P 78 := fun opp => c2924 opp u14 u17 u15 u16 u13 u12 u11 u10 u2
  have u19 : ¬ P 19 := fun opp => c40 opp u0
  have u20 : ¬ P 18 := fun opp => c39 opp u19
  have u21 : ¬ P 15 := fun opp => c33 opp u20
  have u22 : ¬ P 9 := fun opp => c18 opp u21
  have u23 : ¬ P 8 := fun opp => c17 opp u22
  have u24 : ¬ P 14 := fun opp => c31 opp u21
  have u25 : ¬ P 13 := fun opp => c28 opp u24
  have u26 : ¬ P 17 := fun opp => c37 opp u20
  have u27 : ¬ P 16 := fun opp => c35 opp u26
  have u28 : ¬ P 252 := fun opp => c1582 opp u25 u27
  have u29 : ¬ P 248 := fun opp => c1598 opp u25 u27
  have u30 : ¬ P 12 := fun opp => c25 opp u24
  have u31 : ¬ P 11 := fun opp => c23 opp u30
  have u32 : ¬ P 240 := fun opp => c1641 opp u31 u25
  have u33 : ¬ P 236 := fun opp => c1667 opp u31 u25
  have u34 : ¬ P 251 := fun opp => c1584 opp u31 u27
  have u35 : ¬ P 244 := fun opp => c1618 opp u31 u27
  have u36 : ¬ P 10 := fun opp => c20 opp u31
  have u37 : ¬ P 247 := fun opp => c1600 opp u36 u27
  have u38 : ¬ P 243 := fun opp => c1620 opp u36 u27
  have u39 : ¬ P 30 := fun opp => c57 opp u7
  have u40 : ¬ P 237 := fun opp => c376 opp u36 u31 u25 u27 u39
  have u41 : ¬ P 241 := fun opp => c382 opp u36 u31 u25 u27 u39
  have u42 : ¬ P 245 := fun opp => c388 opp u36 u31 u25 u27 u39
  have u43 : ¬ P 249 := fun opp => c394 opp u36 u31 u25 u27 u39
  have u44 : ¬ P 253 := fun opp => c400 opp u36 u31 u25 u27 u39
  have u45 : ¬ P 239 := fun opp => c1643 opp u36 u25
  have u46 : ¬ P 235 := fun opp => c1669 opp u36 u25
  have u47 : ¬ P 238 := fun opp => c1545 arg1 opp u21
  have u48 : ¬ P 82 := fun opp => c2922 opp u47 u46 u45 u44 u43 u42 u41 u40 u38 u37 u22 u35 u34 u9 u33 u32 u29 u28 u23
  have u49 : ¬ P 74 := fun opp => c2916 opp u48 u18 u2
  have u50 : ¬ P 62 := fun opp => c2895 opp u47 u7
  have u51 : ¬ P 70 := fun opp => c2937 opp u0
  have u52 : ¬ P 6 := fun opp => c13 opp u23
  have u53 : ¬ P 5 := fun opp => c11 opp u52
  have u54 : ¬ P 3 := fun opp => c6 opp u52
  have u55 : ¬ P 2 := fun opp => c5 opp u54
  have u56 : ¬ P 1 := fun opp => c3 opp u55
  have u57 : ¬ P 0 := fun opp => c1 opp u56
  have u58 : ¬ P 55 := fun opp => c2349 opp u57 u53
  have u59 : ¬ P 59 := fun opp => c2333 opp u57 u53
  have u60 : ¬ P 63 := fun opp => c2323 opp u57 u31
  have u61 : ¬ P 67 := fun opp => c2310 opp u57 u31
  have u62 : ¬ P 73 := fun opp => c121 opp u57 u55 u53 u31 u8
  have u63 : ¬ P 69 := fun opp => c115 opp u57 u55 u53 u31 u8
  have u64 : ¬ P 65 := fun opp => c109 opp u57 u55 u53 u31 u8
  have u65 : ¬ P 61 := fun opp => c103 opp u57 u55 u53 u31 u8
  have u66 : ¬ P 57 := fun opp => c97 opp u57 u55 u53 u31 u8
  have u67 : ¬ P 64 := fun opp => c2321 opp u55 u31
  have u68 : ¬ P 71 := fun opp => c2294 opp u55 u31
  have u69 : ¬ P 56 := fun opp => c2347 opp u55 u53
  have u70 : ¬ P 60 := fun opp => c2331 opp u55 u53
  have u71 : ¬ P 68 := fun opp => c2308 opp u53 u31
  have u72 : ¬ P 72 := fun opp => c2292 opp u53 u31
  have u73 : ¬ P 7 := fun opp => c15 opp u23
  have u74 : ¬ P 66 := fun opp => c2918 opp arg0 u7
  have u75 : ¬ P 246 := fun opp => c2936 opp u74 u50 u0
  have u76 : P 58 := Classical.byContradiction fun opp => c92 u58 u69 u66 opp u59 u70 u65 u50 u60 u67 u64 u74 u61 u71 u63 u51 u68 u72 u62 u49
  have u77 : ¬ P 250 := fun opp => c1588 opp u76 u73
  have u78 : ¬ P 242 := fun opp => c2666 opp u76 u73 u25
  exact c371 u46 u33 u40 u47 u45 u32 u41 u78 u38 u35 u42 u75 u37 u29 u43 u77 u34 u28 u44 arg0

private theorem r2939 (P : Nat → Prop)
    (c56 : C56 P)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c15 : C15 P)
    (c55 : C55 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c59 : C59 P)
    (c58 : C58 P)
    (c57 : C57 P)
    (c1570 : C1570 P)
    (c1571 : C1571 P)
    (c2635 : C2635 P)
    (c2902 : C2902 P)
    : C2939 P := by
  intro arg0 arg1
  have u0 : ¬ P 29 := fun opp => c56 opp arg1
  have u1 : ¬ P 19 := fun opp => c40 opp u0
  have u2 : ¬ P 18 := fun opp => c39 opp u1
  have u3 : ¬ P 15 := fun opp => c33 opp u2
  have u4 : ¬ P 9 := fun opp => c18 opp u3
  have u5 : ¬ P 8 := fun opp => c17 opp u4
  have u6 : ¬ P 7 := fun opp => c15 opp u5
  have u7 : ¬ P 28 := fun opp => c55 opp u0
  have u8 : ¬ P 25 := fun opp => c49 opp u7
  have u9 : ¬ P 24 := fun opp => c48 opp u8
  have u10 : ¬ P 22 := fun opp => c44 opp u9
  have u11 : ¬ P 21 := fun opp => c43 opp u10
  have u12 : ¬ P 32 := fun opp => c59 opp arg1
  have u13 : ¬ P 31 := fun opp => c58 opp u12
  have u14 : ¬ P 30 := fun opp => c57 opp u13
  have u15 : ¬ P 46 := fun opp => c1570 arg0 opp u11
  have u16 : ¬ P 38 := fun opp => c1571 arg0 opp u6
  have u17 : ¬ P 58 := fun opp => c2635 arg0 opp u6 u14
  exact c2902 u16 u15 u17 u4 u13

private theorem r2940 (P : Nat → Prop)
    (c2939 : C2939 P)
    (c2938 : C2938 P)
    (c59 : C59 P)
    (c58 : C58 P)
    (c2918 : C2918 P)
    (c56 : C56 P)
    (c2937 : C2937 P)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c55 : C55 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c44 : C44 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c152 : C152 P)
    (c146 : C146 P)
    (c140 : C140 P)
    (c134 : C134 P)
    (c128 : C128 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c11 : C11 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c23 : C23 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c43 : C43 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c190 : C190 P)
    (c214 : C214 P)
    (c208 : C208 P)
    (c202 : C202 P)
    (c196 : C196 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c2117 : C2117 P)
    (c2100 : C2100 P)
    (c28 : C28 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c15 : C15 P)
    (c46 : C46 P)
    (c183 : C183 P)
    (c177 : C177 P)
    (c171 : C171 P)
    (c165 : C165 P)
    (c159 : C159 P)
    (c2041 : C2041 P)
    (c2030 : C2030 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c162 : C162 P)
    (c156 : C156 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c224 : C224 P)
    (c218 : C218 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2037 : C2037 P)
    (c2008 : C2008 P)
    (c245 : C245 P)
    (c239 : C239 P)
    (c233 : C233 P)
    (c227 : C227 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c2113 : C2113 P)
    (c2081 : C2081 P)
    (c221 : C221 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c41 : C41 P)
    (c1431 : C1431 P)
    (c1413 : C1413 P)
    (c469 : C469 P)
    (c493 : C493 P)
    (c487 : C487 P)
    (c481 : C481 P)
    (c475 : C475 P)
    (c1391 : C1391 P)
    (c1370 : C1370 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c1389 : C1389 P)
    (c1357 : C1357 P)
    (c2095 : C2095 P)
    (c2075 : C2075 P)
    (c37 : C37 P)
    (c35 : C35 P)
    (c1368 : C1368 P)
    (c1354 : C1354 P)
    (c1428 : C1428 P)
    (c1411 : C1411 P)
    (c2023 : C2023 P)
    (c2004 : C2004 P)
    (c53 : C53 P)
    (c1486 : C1486 P)
    (c2268 : C2268 P)
    (c2915 : C2915 P)
    (c2916 : C2916 P)
    (c92 : C92 P)
    (c1338 : C1338 P)
    (c2185 : C2185 P)
    (c2784 : C2784 P)
    (c2790 : C2790 P)
    (c2895 : C2895 P)
    (c123 : C123 P)
    (c1648 : C1648 P)
    (c2675 : C2675 P)
    (c1988 : C1988 P)
    (c2009 : C2009 P)
    (c2061 : C2061 P)
    (c2082 : C2082 P)
    (c2144 : C2144 P)
    (c2160 : C2160 P)
    (c154 : C154 P)
    (c2129 : C2129 P)
    (c185 : C185 P)
    (c770 : C770 P)
    (c2042 : C2042 P)
    (c2674 : C2674 P)
    (c216 : C216 P)
    (c1371 : C1371 P)
    (c1392 : C1392 P)
    (c2586 : C2586 P)
    (c464 : C464 P)
    : C2940 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 254 := fun opp => c2939 opp arg2
  have u1 : ¬ P 258 := fun opp => c2938 u0 opp arg2
  have u2 : ¬ P 32 := fun opp => c59 opp arg2
  have u3 : ¬ P 31 := fun opp => c58 opp u2
  have u4 : ¬ P 66 := fun opp => c2918 opp u0 u3
  have u5 : ¬ P 29 := fun opp => c56 opp arg2
  have u6 : ¬ P 70 := fun opp => c2937 opp u5
  have u7 : ¬ P 19 := fun opp => c40 opp u5
  have u8 : ¬ P 18 := fun opp => c39 opp u7
  have u9 : ¬ P 15 := fun opp => c33 opp u8
  have u10 : ¬ P 14 := fun opp => c31 opp u9
  have u11 : ¬ P 12 := fun opp => c25 opp u10
  have u12 : ¬ P 9 := fun opp => c18 opp u9
  have u13 : ¬ P 8 := fun opp => c17 opp u12
  have u14 : ¬ P 6 := fun opp => c13 opp u13
  have u15 : ¬ P 28 := fun opp => c55 opp u5
  have u16 : ¬ P 25 := fun opp => c49 opp u15
  have u17 : ¬ P 24 := fun opp => c48 opp u16
  have u18 : ¬ P 22 := fun opp => c44 opp u17
  have u19 : ¬ P 3 := fun opp => c6 opp u14
  have u20 : ¬ P 2 := fun opp => c5 opp u19
  have u21 : ¬ P 1 := fun opp => c3 opp u20
  have u22 : ¬ P 0 := fun opp => c1 opp u21
  have u23 : ¬ P 93 := fun opp => c152 opp u22 u19 u14 u11 u18
  have u24 : ¬ P 89 := fun opp => c146 opp u22 u19 u14 u11 u18
  have u25 : ¬ P 85 := fun opp => c140 opp u22 u19 u14 u11 u18
  have u26 : ¬ P 81 := fun opp => c134 opp u22 u19 u14 u11 u18
  have u27 : ¬ P 77 := fun opp => c128 opp u22 u19 u14 u11 u18
  have u28 : ¬ P 75 := fun opp => c2281 opp u22 u14
  have u29 : ¬ P 79 := fun opp => c2265 opp u22 u14
  have u30 : ¬ P 83 := fun opp => c2253 opp u22 u11
  have u31 : ¬ P 87 := fun opp => c2238 opp u22 u11
  have u32 : ¬ P 5 := fun opp => c11 opp u14
  have u33 : ¬ P 55 := fun opp => c2349 opp u22 u32
  have u34 : ¬ P 59 := fun opp => c2333 opp u22 u32
  have u35 : ¬ P 11 := fun opp => c23 opp u11
  have u36 : ¬ P 63 := fun opp => c2323 opp u22 u35
  have u37 : ¬ P 67 := fun opp => c2310 opp u22 u35
  have u38 : ¬ P 21 := fun opp => c43 opp u18
  have u39 : ¬ P 73 := fun opp => c121 opp u22 u20 u32 u35 u38
  have u40 : ¬ P 69 := fun opp => c115 opp u22 u20 u32 u35 u38
  have u41 : ¬ P 65 := fun opp => c109 opp u22 u20 u32 u35 u38
  have u42 : ¬ P 61 := fun opp => c103 opp u22 u20 u32 u35 u38
  have u43 : ¬ P 57 := fun opp => c97 opp u22 u20 u32 u35 u38
  have u44 : ¬ P 117 := fun opp => c190 opp u21 u19 u13 u10 u17
  have u45 : ¬ P 133 := fun opp => c214 opp u21 u19 u13 u10 u17
  have u46 : ¬ P 129 := fun opp => c208 opp u21 u19 u13 u10 u17
  have u47 : ¬ P 125 := fun opp => c202 opp u21 u19 u13 u10 u17
  have u48 : ¬ P 121 := fun opp => c196 opp u21 u19 u13 u10 u17
  have u49 : ¬ P 115 := fun opp => c2143 opp u21 u13
  have u50 : ¬ P 119 := fun opp => c2127 opp u21 u13
  have u51 : ¬ P 123 := fun opp => c2117 opp u21 u10
  have u52 : ¬ P 127 := fun opp => c2100 opp u21 u10
  have u53 : ¬ P 13 := fun opp => c28 opp u10
  have u54 : ¬ P 103 := fun opp => c2183 opp u21 u53
  have u55 : ¬ P 107 := fun opp => c2173 opp u21 u53
  have u56 : ¬ P 7 := fun opp => c15 opp u13
  have u57 : ¬ P 23 := fun opp => c46 opp u17
  have u58 : ¬ P 113 := fun opp => c183 opp u21 u20 u56 u53 u57
  have u59 : ¬ P 109 := fun opp => c177 opp u21 u20 u56 u53 u57
  have u60 : ¬ P 105 := fun opp => c171 opp u21 u20 u56 u53 u57
  have u61 : ¬ P 101 := fun opp => c165 opp u21 u20 u56 u53 u57
  have u62 : ¬ P 97 := fun opp => c159 opp u21 u20 u56 u53 u57
  have u63 : ¬ P 143 := fun opp => c2041 opp u20 u9
  have u64 : ¬ P 147 := fun opp => c2030 opp u20 u9
  have u65 : ¬ P 64 := fun opp => c2321 opp u20 u35
  have u66 : ¬ P 71 := fun opp => c2294 opp u20 u35
  have u67 : ¬ P 99 := fun opp => c162 opp u21 u20 u56 u53 u57
  have u68 : ¬ P 95 := fun opp => c156 opp u21 u20 u56 u53 u57
  have u69 : ¬ P 96 := fun opp => c2198 opp u20 u56
  have u70 : ¬ P 100 := fun opp => c2190 opp u20 u56
  have u71 : ¬ P 104 := fun opp => c2182 opp u20 u53
  have u72 : ¬ P 111 := fun opp => c2159 opp u20 u53
  have u73 : ¬ P 56 := fun opp => c2347 opp u20 u32
  have u74 : ¬ P 60 := fun opp => c2331 opp u20 u32
  have u75 : ¬ P 139 := fun opp => c224 opp u20 u19 u12 u9 u16
  have u76 : ¬ P 135 := fun opp => c218 opp u20 u19 u12 u9 u16
  have u77 : ¬ P 136 := fun opp => c2058 opp u19 u12
  have u78 : ¬ P 140 := fun opp => c2048 opp u19 u12
  have u79 : ¬ P 144 := fun opp => c2037 opp u19 u9
  have u80 : ¬ P 151 := fun opp => c2008 opp u19 u9
  have u81 : ¬ P 153 := fun opp => c245 opp u20 u19 u12 u9 u16
  have u82 : ¬ P 149 := fun opp => c239 opp u20 u19 u12 u9 u16
  have u83 : ¬ P 145 := fun opp => c233 opp u20 u19 u12 u9 u16
  have u84 : ¬ P 141 := fun opp => c227 opp u20 u19 u12 u9 u16
  have u85 : ¬ P 84 := fun opp => c2251 opp u19 u11
  have u86 : ¬ P 91 := fun opp => c2217 opp u19 u11
  have u87 : ¬ P 116 := fun opp => c2141 opp u19 u13
  have u88 : ¬ P 120 := fun opp => c2125 opp u19 u13
  have u89 : ¬ P 124 := fun opp => c2113 opp u19 u10
  have u90 : ¬ P 131 := fun opp => c2081 opp u19 u10
  have u91 : ¬ P 137 := fun opp => c221 opp u20 u19 u12 u9 u16
  have u92 : ¬ P 68 := fun opp => c2308 opp u32 u35
  have u93 : ¬ P 72 := fun opp => c2292 opp u32 u35
  have u94 : ¬ P 76 := fun opp => c2279 opp u19 u14
  have u95 : ¬ P 80 := fun opp => c2263 opp u19 u14
  have u96 : ¬ P 20 := fun opp => c41 opp u38
  have u97 : ¬ P 295 := fun opp => c1431 opp u53 u9
  have u98 : ¬ P 299 := fun opp => c1413 opp u53 u9
  have u99 : ¬ P 297 := fun opp => c469 opp u53 u10 u9 u7 arg2
  have u100 : ¬ P 313 := fun opp => c493 opp u53 u10 u9 u7 arg2
  have u101 : ¬ P 309 := fun opp => c487 opp u53 u10 u9 u7 arg2
  have u102 : ¬ P 305 := fun opp => c481 opp u53 u10 u9 u7 arg2
  have u103 : ¬ P 301 := fun opp => c475 opp u53 u10 u9 u7 arg2
  have u104 : ¬ P 303 := fun opp => c1391 opp u53 u7
  have u105 : ¬ P 307 := fun opp => c1370 opp u53 u7
  have u106 : ¬ P 108 := fun opp => c2172 opp u56 u53
  have u107 : ¬ P 112 := fun opp => c2156 opp u56 u53
  have u108 : ¬ P 88 := fun opp => c2235 opp u14 u11
  have u109 : ¬ P 92 := fun opp => c2214 opp u14 u11
  have u110 : ¬ P 304 := fun opp => c1389 opp u10 u7
  have u111 : ¬ P 311 := fun opp => c1357 opp u10 u7
  have u112 : ¬ P 128 := fun opp => c2095 opp u13 u10
  have u113 : ¬ P 132 := fun opp => c2075 opp u13 u10
  have u114 : ¬ P 17 := fun opp => c37 opp u8
  have u115 : ¬ P 16 := fun opp => c35 opp u114
  have u116 : ¬ P 308 := fun opp => c1368 opp u9 u7
  have u117 : ¬ P 312 := fun opp => c1354 opp u9 u7
  have u118 : ¬ P 296 := fun opp => c1428 opp u10 u9
  have u119 : ¬ P 300 := fun opp => c1411 opp u10 u9
  have u120 : ¬ P 148 := fun opp => c2023 opp u12 u9
  have u121 : ¬ P 152 := fun opp => c2004 opp u12 u9
  have u122 : ¬ P 27 := fun opp => c53 opp u15
  have u123 : ¬ P 274 := fun opp => c1486 opp arg0 u13
  have u124 : ¬ P 78 := fun opp => c2268 opp arg0 u13
  have u125 : ¬ P 82 := fun opp => c2915 opp u123 u1 u3
  have u126 : ¬ P 74 := fun opp => c2916 opp u125 u124 u122
  have u127 : P 62 := Classical.byContradiction fun opp => c92 u33 u73 u43 arg1 u34 u74 u42 opp u36 u65 u41 u4 u37 u92 u40 u6 u66 u93 u39 u126
  have u128 : ¬ P 314 := fun opp => c1338 opp u127 u3
  have u129 : ¬ P 102 := fun opp => c2185 opp u127 u96
  have u130 : ¬ P 90 := fun opp => c2784 opp u127 u14 u12
  have u131 : ¬ P 86 := fun opp => c2790 opp u127 u19 u12
  have u132 : P 238 := Classical.byContradiction fun opp => c2895 u127 opp u3
  have u133 : P 94 := Classical.byContradiction fun opp => c123 u28 u94 u27 u124 u29 u95 u26 u125 u30 u85 u25 u131 u31 u108 u24 u130 u86 u109 u23 opp
  have u134 : ¬ P 106 := fun opp => c1648 u132 opp u133
  have u135 : ¬ P 126 := fun opp => c2675 u132 opp u133 u9
  have u136 : ¬ P 154 := fun opp => c1988 opp u133 u8
  have u137 : ¬ P 150 := fun opp => c2009 opp u133 u8
  have u138 : ¬ P 134 := fun opp => c2061 opp u133 u114
  have u139 : ¬ P 130 := fun opp => c2082 opp u133 u114
  have u140 : ¬ P 114 := fun opp => c2144 opp u133 u115
  have u141 : ¬ P 110 := fun opp => c2160 opp u133 u115
  have u142 : P 98 := Classical.byContradiction fun opp => c154 u68 u69 u62 opp u67 u70 u61 u129 u54 u71 u60 u134 u55 u106 u59 u141 u72 u107 u58 u140
  have u143 : ¬ P 118 := fun opp => c2129 opp u142 u12
  have u144 : P 122 := Classical.byContradiction fun opp => c185 u49 u87 u44 u143 u50 u88 u48 opp u51 u89 u47 u135 u52 u112 u46 u139 u90 u113 u45 u138
  have u145 : ¬ P 310 := fun opp => c770 opp u144
  have u146 : ¬ P 142 := fun opp => c2042 opp u144 u57
  have u147 : ¬ P 138 := fun opp => c2674 u132 opp u144 u133
  have u148 : P 146 := Classical.byContradiction fun opp => c216 u76 u77 u91 u147 u75 u78 u84 u146 u63 u79 u83 opp u64 u120 u82 u137 u80 u121 u81 u136
  have u149 : ¬ P 306 := fun opp => c1371 opp u148 u57
  have u150 : ¬ P 302 := fun opp => c1392 opp u148 u57
  have u151 : ¬ P 298 := fun opp => c2586 opp u148 u133 u115
  exact c464 u97 u118 u99 u151 u98 u119 u103 u150 u104 u110 u102 u149 u105 u116 u101 u145 u111 u117 u100 u128

private theorem r2941 (P : Nat → Prop)
    (c59 : C59 P)
    (c58 : C58 P)
    (c2939 : C2939 P)
    (c2938 : C2938 P)
    (c56 : C56 P)
    (c55 : C55 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c44 : C44 P)
    (c1485 : C1485 P)
    (c2915 : C2915 P)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c2785 : C2785 P)
    (c2240 : C2240 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c152 : C152 P)
    (c146 : C146 P)
    (c140 : C140 P)
    (c134 : C134 P)
    (c128 : C128 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c190 : C190 P)
    (c214 : C214 P)
    (c208 : C208 P)
    (c202 : C202 P)
    (c196 : C196 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c2117 : C2117 P)
    (c2100 : C2100 P)
    (c28 : C28 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c15 : C15 P)
    (c46 : C46 P)
    (c183 : C183 P)
    (c177 : C177 P)
    (c171 : C171 P)
    (c165 : C165 P)
    (c159 : C159 P)
    (c2041 : C2041 P)
    (c2030 : C2030 P)
    (c162 : C162 P)
    (c156 : C156 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c224 : C224 P)
    (c218 : C218 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2037 : C2037 P)
    (c2008 : C2008 P)
    (c245 : C245 P)
    (c239 : C239 P)
    (c233 : C233 P)
    (c227 : C227 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c2113 : C2113 P)
    (c2081 : C2081 P)
    (c221 : C221 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1431 : C1431 P)
    (c1413 : C1413 P)
    (c469 : C469 P)
    (c493 : C493 P)
    (c487 : C487 P)
    (c481 : C481 P)
    (c475 : C475 P)
    (c1391 : C1391 P)
    (c1370 : C1370 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c1389 : C1389 P)
    (c1357 : C1357 P)
    (c2095 : C2095 P)
    (c2075 : C2075 P)
    (c37 : C37 P)
    (c35 : C35 P)
    (c1368 : C1368 P)
    (c1354 : C1354 P)
    (c1428 : C1428 P)
    (c1411 : C1411 P)
    (c2023 : C2023 P)
    (c2004 : C2004 P)
    (c1338 : C1338 P)
    (c2185 : C2185 P)
    (c2797 : C2797 P)
    (c2895 : C2895 P)
    (c123 : C123 P)
    (c1648 : C1648 P)
    (c2675 : C2675 P)
    (c1988 : C1988 P)
    (c2009 : C2009 P)
    (c2061 : C2061 P)
    (c2082 : C2082 P)
    (c2144 : C2144 P)
    (c2160 : C2160 P)
    (c154 : C154 P)
    (c2129 : C2129 P)
    (c185 : C185 P)
    (c770 : C770 P)
    (c2042 : C2042 P)
    (c2674 : C2674 P)
    (c216 : C216 P)
    (c1371 : C1371 P)
    (c1392 : C1392 P)
    (c2586 : C2586 P)
    (c464 : C464 P)
    : C2941 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 32 := fun opp => c59 opp arg2
  have u1 : ¬ P 31 := fun opp => c58 opp u0
  have u2 : ¬ P 254 := fun opp => c2939 opp arg2
  have u3 : ¬ P 258 := fun opp => c2938 u2 opp arg2
  have u4 : ¬ P 29 := fun opp => c56 opp arg2
  have u5 : ¬ P 28 := fun opp => c55 opp u4
  have u6 : ¬ P 25 := fun opp => c49 opp u5
  have u7 : ¬ P 24 := fun opp => c48 opp u6
  have u8 : ¬ P 22 := fun opp => c44 opp u7
  have u9 : ¬ P 274 := fun opp => c1485 opp arg1 u8
  have u10 : ¬ P 82 := fun opp => c2915 opp u9 u3 u1
  have u11 : ¬ P 19 := fun opp => c40 opp u4
  have u12 : ¬ P 18 := fun opp => c39 opp u11
  have u13 : ¬ P 15 := fun opp => c33 opp u12
  have u14 : ¬ P 14 := fun opp => c31 opp u13
  have u15 : ¬ P 12 := fun opp => c25 opp u14
  have u16 : ¬ P 90 := fun opp => c2785 opp arg1 u15 u14
  have u17 : ¬ P 86 := fun opp => c2240 opp arg1 u14
  have u18 : ¬ P 9 := fun opp => c18 opp u13
  have u19 : ¬ P 8 := fun opp => c17 opp u18
  have u20 : ¬ P 6 := fun opp => c13 opp u19
  have u21 : ¬ P 3 := fun opp => c6 opp u20
  have u22 : ¬ P 2 := fun opp => c5 opp u21
  have u23 : ¬ P 1 := fun opp => c3 opp u22
  have u24 : ¬ P 0 := fun opp => c1 opp u23
  have u25 : ¬ P 93 := fun opp => c152 opp u24 u21 u20 u15 u8
  have u26 : ¬ P 89 := fun opp => c146 opp u24 u21 u20 u15 u8
  have u27 : ¬ P 85 := fun opp => c140 opp u24 u21 u20 u15 u8
  have u28 : ¬ P 81 := fun opp => c134 opp u24 u21 u20 u15 u8
  have u29 : ¬ P 77 := fun opp => c128 opp u24 u21 u20 u15 u8
  have u30 : ¬ P 75 := fun opp => c2281 opp u24 u20
  have u31 : ¬ P 79 := fun opp => c2265 opp u24 u20
  have u32 : ¬ P 83 := fun opp => c2253 opp u24 u15
  have u33 : ¬ P 87 := fun opp => c2238 opp u24 u15
  have u34 : ¬ P 117 := fun opp => c190 opp u23 u21 u19 u14 u7
  have u35 : ¬ P 133 := fun opp => c214 opp u23 u21 u19 u14 u7
  have u36 : ¬ P 129 := fun opp => c208 opp u23 u21 u19 u14 u7
  have u37 : ¬ P 125 := fun opp => c202 opp u23 u21 u19 u14 u7
  have u38 : ¬ P 121 := fun opp => c196 opp u23 u21 u19 u14 u7
  have u39 : ¬ P 115 := fun opp => c2143 opp u23 u19
  have u40 : ¬ P 119 := fun opp => c2127 opp u23 u19
  have u41 : ¬ P 123 := fun opp => c2117 opp u23 u14
  have u42 : ¬ P 127 := fun opp => c2100 opp u23 u14
  have u43 : ¬ P 13 := fun opp => c28 opp u14
  have u44 : ¬ P 103 := fun opp => c2183 opp u23 u43
  have u45 : ¬ P 107 := fun opp => c2173 opp u23 u43
  have u46 : ¬ P 7 := fun opp => c15 opp u19
  have u47 : ¬ P 23 := fun opp => c46 opp u7
  have u48 : ¬ P 113 := fun opp => c183 opp u23 u22 u46 u43 u47
  have u49 : ¬ P 109 := fun opp => c177 opp u23 u22 u46 u43 u47
  have u50 : ¬ P 105 := fun opp => c171 opp u23 u22 u46 u43 u47
  have u51 : ¬ P 101 := fun opp => c165 opp u23 u22 u46 u43 u47
  have u52 : ¬ P 97 := fun opp => c159 opp u23 u22 u46 u43 u47
  have u53 : ¬ P 143 := fun opp => c2041 opp u22 u13
  have u54 : ¬ P 147 := fun opp => c2030 opp u22 u13
  have u55 : ¬ P 99 := fun opp => c162 opp u23 u22 u46 u43 u47
  have u56 : ¬ P 95 := fun opp => c156 opp u23 u22 u46 u43 u47
  have u57 : ¬ P 96 := fun opp => c2198 opp u22 u46
  have u58 : ¬ P 100 := fun opp => c2190 opp u22 u46
  have u59 : ¬ P 104 := fun opp => c2182 opp u22 u43
  have u60 : ¬ P 111 := fun opp => c2159 opp u22 u43
  have u61 : ¬ P 139 := fun opp => c224 opp u22 u21 u18 u13 u6
  have u62 : ¬ P 135 := fun opp => c218 opp u22 u21 u18 u13 u6
  have u63 : ¬ P 136 := fun opp => c2058 opp u21 u18
  have u64 : ¬ P 140 := fun opp => c2048 opp u21 u18
  have u65 : ¬ P 144 := fun opp => c2037 opp u21 u13
  have u66 : ¬ P 151 := fun opp => c2008 opp u21 u13
  have u67 : ¬ P 153 := fun opp => c245 opp u22 u21 u18 u13 u6
  have u68 : ¬ P 149 := fun opp => c239 opp u22 u21 u18 u13 u6
  have u69 : ¬ P 145 := fun opp => c233 opp u22 u21 u18 u13 u6
  have u70 : ¬ P 141 := fun opp => c227 opp u22 u21 u18 u13 u6
  have u71 : ¬ P 84 := fun opp => c2251 opp u21 u15
  have u72 : ¬ P 91 := fun opp => c2217 opp u21 u15
  have u73 : ¬ P 116 := fun opp => c2141 opp u21 u19
  have u74 : ¬ P 120 := fun opp => c2125 opp u21 u19
  have u75 : ¬ P 124 := fun opp => c2113 opp u21 u14
  have u76 : ¬ P 131 := fun opp => c2081 opp u21 u14
  have u77 : ¬ P 137 := fun opp => c221 opp u22 u21 u18 u13 u6
  have u78 : ¬ P 76 := fun opp => c2279 opp u21 u20
  have u79 : ¬ P 80 := fun opp => c2263 opp u21 u20
  have u80 : ¬ P 21 := fun opp => c43 opp u8
  have u81 : ¬ P 20 := fun opp => c41 opp u80
  have u82 : ¬ P 295 := fun opp => c1431 opp u43 u13
  have u83 : ¬ P 299 := fun opp => c1413 opp u43 u13
  have u84 : ¬ P 297 := fun opp => c469 opp u43 u14 u13 u11 arg2
  have u85 : ¬ P 313 := fun opp => c493 opp u43 u14 u13 u11 arg2
  have u86 : ¬ P 309 := fun opp => c487 opp u43 u14 u13 u11 arg2
  have u87 : ¬ P 305 := fun opp => c481 opp u43 u14 u13 u11 arg2
  have u88 : ¬ P 301 := fun opp => c475 opp u43 u14 u13 u11 arg2
  have u89 : ¬ P 303 := fun opp => c1391 opp u43 u11
  have u90 : ¬ P 307 := fun opp => c1370 opp u43 u11
  have u91 : ¬ P 108 := fun opp => c2172 opp u46 u43
  have u92 : ¬ P 112 := fun opp => c2156 opp u46 u43
  have u93 : ¬ P 88 := fun opp => c2235 opp u20 u15
  have u94 : ¬ P 92 := fun opp => c2214 opp u20 u15
  have u95 : ¬ P 304 := fun opp => c1389 opp u14 u11
  have u96 : ¬ P 311 := fun opp => c1357 opp u14 u11
  have u97 : ¬ P 128 := fun opp => c2095 opp u19 u14
  have u98 : ¬ P 132 := fun opp => c2075 opp u19 u14
  have u99 : ¬ P 17 := fun opp => c37 opp u12
  have u100 : ¬ P 16 := fun opp => c35 opp u99
  have u101 : ¬ P 308 := fun opp => c1368 opp u13 u11
  have u102 : ¬ P 312 := fun opp => c1354 opp u13 u11
  have u103 : ¬ P 296 := fun opp => c1428 opp u14 u13
  have u104 : ¬ P 300 := fun opp => c1411 opp u14 u13
  have u105 : ¬ P 148 := fun opp => c2023 opp u18 u13
  have u106 : ¬ P 152 := fun opp => c2004 opp u18 u13
  have u107 : ¬ P 314 := fun opp => c1338 opp arg0 u1
  have u108 : ¬ P 102 := fun opp => c2185 opp arg0 u81
  have u109 : ¬ P 78 := fun opp => c2797 opp arg0 u24 u18
  have u110 : P 238 := Classical.byContradiction fun opp => c2895 arg0 opp u1
  have u111 : P 94 := Classical.byContradiction fun opp => c123 u30 u78 u29 u109 u31 u79 u28 u10 u32 u71 u27 u17 u33 u93 u26 u16 u72 u94 u25 opp
  have u112 : ¬ P 106 := fun opp => c1648 u110 opp u111
  have u113 : ¬ P 126 := fun opp => c2675 u110 opp u111 u13
  have u114 : ¬ P 154 := fun opp => c1988 opp u111 u12
  have u115 : ¬ P 150 := fun opp => c2009 opp u111 u12
  have u116 : ¬ P 134 := fun opp => c2061 opp u111 u99
  have u117 : ¬ P 130 := fun opp => c2082 opp u111 u99
  have u118 : ¬ P 114 := fun opp => c2144 opp u111 u100
  have u119 : ¬ P 110 := fun opp => c2160 opp u111 u100
  have u120 : P 98 := Classical.byContradiction fun opp => c154 u56 u57 u52 opp u55 u58 u51 u108 u44 u59 u50 u112 u45 u91 u49 u119 u60 u92 u48 u118
  have u121 : ¬ P 118 := fun opp => c2129 opp u120 u18
  have u122 : P 122 := Classical.byContradiction fun opp => c185 u39 u73 u34 u121 u40 u74 u38 opp u41 u75 u37 u113 u42 u97 u36 u117 u76 u98 u35 u116
  have u123 : ¬ P 310 := fun opp => c770 opp u122
  have u124 : ¬ P 142 := fun opp => c2042 opp u122 u47
  have u125 : ¬ P 138 := fun opp => c2674 u110 opp u122 u111
  have u126 : P 146 := Classical.byContradiction fun opp => c216 u62 u63 u77 u125 u61 u64 u70 u124 u53 u65 u69 opp u54 u105 u68 u115 u66 u106 u67 u114
  have u127 : ¬ P 306 := fun opp => c1371 opp u126 u47
  have u128 : ¬ P 302 := fun opp => c1392 opp u126 u47
  have u129 : ¬ P 298 := fun opp => c2586 opp u126 u111 u100
  exact c464 u82 u103 u84 u129 u83 u104 u88 u128 u89 u95 u87 u127 u90 u101 u86 u123 u96 u102 u85 u107

private theorem r2942 (P : Nat → Prop)
    (c2939 : C2939 P)
    (c2938 : C2938 P)
    (c59 : C59 P)
    (c58 : C58 P)
    (c2918 : C2918 P)
    (c56 : C56 P)
    (c2937 : C2937 P)
    (c40 : C40 P)
    (c39 : C39 P)
    (c33 : C33 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c55 : C55 P)
    (c49 : C49 P)
    (c48 : C48 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c37 : C37 P)
    (c20 : C20 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c407 : C407 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c53 : C53 P)
    (c2940 : C2940 P)
    (c2902 : C2902 P)
    (c1485 : C1485 P)
    (c2240 : C2240 P)
    (c2915 : C2915 P)
    (c2941 : C2941 P)
    (c92 : C92 P)
    (c2888 : C2888 P)
    (c1507 : C1507 P)
    (c2611 : C2611 P)
    (c2615 : C2615 P)
    (c402 : C402 P)
    : C2942 P := by
  intro arg0 arg1
  have u0 : ¬ P 254 := fun opp => c2939 opp arg1
  have u1 : ¬ P 258 := fun opp => c2938 u0 opp arg1
  have u2 : ¬ P 32 := fun opp => c59 opp arg1
  have u3 : ¬ P 31 := fun opp => c58 opp u2
  have u4 : ¬ P 66 := fun opp => c2918 opp u0 u3
  have u5 : ¬ P 29 := fun opp => c56 opp arg1
  have u6 : ¬ P 70 := fun opp => c2937 opp u5
  have u7 : ¬ P 19 := fun opp => c40 opp u5
  have u8 : ¬ P 18 := fun opp => c39 opp u7
  have u9 : ¬ P 15 := fun opp => c33 opp u8
  have u10 : ¬ P 9 := fun opp => c18 opp u9
  have u11 : ¬ P 8 := fun opp => c17 opp u10
  have u12 : ¬ P 6 := fun opp => c13 opp u11
  have u13 : ¬ P 5 := fun opp => c11 opp u12
  have u14 : ¬ P 3 := fun opp => c6 opp u12
  have u15 : ¬ P 2 := fun opp => c5 opp u14
  have u16 : ¬ P 1 := fun opp => c3 opp u15
  have u17 : ¬ P 0 := fun opp => c1 opp u16
  have u18 : ¬ P 55 := fun opp => c2349 opp u17 u13
  have u19 : ¬ P 59 := fun opp => c2333 opp u17 u13
  have u20 : ¬ P 14 := fun opp => c31 opp u9
  have u21 : ¬ P 12 := fun opp => c25 opp u20
  have u22 : ¬ P 11 := fun opp => c23 opp u21
  have u23 : ¬ P 63 := fun opp => c2323 opp u17 u22
  have u24 : ¬ P 67 := fun opp => c2310 opp u17 u22
  have u25 : ¬ P 28 := fun opp => c55 opp u5
  have u26 : ¬ P 25 := fun opp => c49 opp u25
  have u27 : ¬ P 24 := fun opp => c48 opp u26
  have u28 : ¬ P 22 := fun opp => c44 opp u27
  have u29 : ¬ P 21 := fun opp => c43 opp u28
  have u30 : ¬ P 73 := fun opp => c121 opp u17 u15 u13 u22 u29
  have u31 : ¬ P 69 := fun opp => c115 opp u17 u15 u13 u22 u29
  have u32 : ¬ P 65 := fun opp => c109 opp u17 u15 u13 u22 u29
  have u33 : ¬ P 61 := fun opp => c103 opp u17 u15 u13 u22 u29
  have u34 : ¬ P 57 := fun opp => c97 opp u17 u15 u13 u22 u29
  have u35 : ¬ P 64 := fun opp => c2321 opp u15 u22
  have u36 : ¬ P 71 := fun opp => c2294 opp u15 u22
  have u37 : ¬ P 17 := fun opp => c37 opp u8
  have u38 : ¬ P 10 := fun opp => c20 opp u22
  have u39 : ¬ P 265 := fun opp => c419 opp u38 u21 u20 u37 u3
  have u40 : ¬ P 261 := fun opp => c413 opp u38 u21 u20 u37 u3
  have u41 : ¬ P 255 := fun opp => c1566 opp u38 u20
  have u42 : ¬ P 259 := fun opp => c1543 opp u38 u20
  have u43 : ¬ P 273 := fun opp => c431 opp u38 u21 u20 u37 u3
  have u44 : ¬ P 269 := fun opp => c425 opp u38 u21 u20 u37 u3
  have u45 : ¬ P 263 := fun opp => c1532 opp u38 u37
  have u46 : ¬ P 267 := fun opp => c1520 opp u38 u37
  have u47 : ¬ P 257 := fun opp => c407 opp u38 u21 u20 u37 u3
  have u48 : ¬ P 56 := fun opp => c2347 opp u15 u13
  have u49 : ¬ P 60 := fun opp => c2331 opp u15 u13
  have u50 : ¬ P 68 := fun opp => c2308 opp u13 u22
  have u51 : ¬ P 72 := fun opp => c2292 opp u13 u22
  have u52 : ¬ P 264 := fun opp => c1530 opp u21 u37
  have u53 : ¬ P 271 := fun opp => c1506 opp u21 u37
  have u54 : ¬ P 256 := fun opp => c1564 opp u21 u20
  have u55 : ¬ P 260 := fun opp => c1541 opp u21 u20
  have u56 : ¬ P 268 := fun opp => c1518 opp u20 u37
  have u57 : ¬ P 272 := fun opp => c1504 opp u20 u37
  have u58 : ¬ P 27 := fun opp => c53 opp u25
  have u59 : ¬ P 38 := fun opp => c2940 opp arg0 arg1
  have u60 : P 46 := Classical.byContradiction fun opp => c2902 u59 opp arg0 u10 u3
  have u61 : ¬ P 274 := fun opp => c1485 opp u60 u28
  have u62 : ¬ P 86 := fun opp => c2240 opp u60 u20
  have u63 : ¬ P 82 := fun opp => c2915 opp u61 u1 u3
  have u64 : ¬ P 62 := fun opp => c2941 opp u60 arg1
  have u65 : P 74 := Classical.byContradiction fun opp => c92 u18 u48 u34 arg0 u19 u49 u33 u64 u23 u35 u32 u4 u24 u50 u31 u6 u36 u51 u30 opp
  have u66 : P 78 := Classical.byContradiction fun opp => c2888 u65 u62 u63 opp u58
  have u67 : ¬ P 270 := fun opp => c1507 opp u66 u11
  have u68 : ¬ P 266 := fun opp => c2611 opp u66 u11 u37
  have u69 : ¬ P 262 := fun opp => c2615 opp u66 u11 u20
  exact c402 u41 u54 u47 u1 u42 u55 u40 u69 u45 u52 u39 u68 u46 u56 u44 u67 u53 u57 u43 u61

private theorem r2943 (P : Nat → Prop)
    (c56 : C56 P)
    (c59 : C59 P)
    (c40 : C40 P)
    (c55 : C55 P)
    (c58 : C58 P)
    (c39 : C39 P)
    (c49 : C49 P)
    (c53 : C53 P)
    (c57 : C57 P)
    (c33 : C33 P)
    (c37 : C37 P)
    (c48 : C48 P)
    (c51 : C51 P)
    (c18 : C18 P)
    (c31 : C31 P)
    (c35 : C35 P)
    (c44 : C44 P)
    (c46 : C46 P)
    (c1157 : C1157 P)
    (c1177 : C1177 P)
    (c17 : C17 P)
    (c25 : C25 P)
    (c28 : C28 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c43 : C43 P)
    (c1210 : C1210 P)
    (c1221 : C1221 P)
    (c15 : C15 P)
    (c23 : C23 P)
    (c1641 : C1641 P)
    (c1667 : C1667 P)
    (c41 : C41 P)
    (c1159 : C1159 P)
    (c1196 : C1196 P)
    (c20 : C20 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c531 : C531 P)
    (c549 : C549 P)
    (c555 : C555 P)
    (c1179 : C1179 P)
    (c1198 : C1198 P)
    (c543 : C543 P)
    (c1212 : C1212 P)
    (c1223 : C1223 P)
    (c537 : C537 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c376 : C376 P)
    (c382 : C382 P)
    (c388 : C388 P)
    (c394 : C394 P)
    (c400 : C400 P)
    (c1643 : C1643 P)
    (c1669 : C1669 P)
    (c2939 : C2939 P)
    (c2942 : C2942 P)
    (c755 : C755 P)
    (c1142 : C1142 P)
    (c1180 : C1180 P)
    (c1588 : C1588 P)
    (c2653 : C2653 P)
    (c2666 : C2666 P)
    (c371 : C371 P)
    (c759 : C759 P)
    (c1199 : C1199 P)
    (c526 : C526 P)
    : C2943 P := by
  intro arg0
  have u0 : ¬ P 29 := fun opp => c56 opp arg0
  have u1 : ¬ P 32 := fun opp => c59 opp arg0
  have u2 : ¬ P 19 := fun opp => c40 opp u0
  have u3 : ¬ P 28 := fun opp => c55 opp u0
  have u4 : ¬ P 31 := fun opp => c58 opp u1
  have u5 : ¬ P 18 := fun opp => c39 opp u2
  have u6 : ¬ P 25 := fun opp => c49 opp u3
  have u7 : ¬ P 27 := fun opp => c53 opp u3
  have u8 : ¬ P 30 := fun opp => c57 opp u4
  have u9 : ¬ P 15 := fun opp => c33 opp u5
  have u10 : ¬ P 17 := fun opp => c37 opp u5
  have u11 : ¬ P 24 := fun opp => c48 opp u6
  have u12 : ¬ P 26 := fun opp => c51 opp u7
  have u13 : ¬ P 9 := fun opp => c18 opp u9
  have u14 : ¬ P 14 := fun opp => c31 opp u9
  have u15 : ¬ P 16 := fun opp => c35 opp u10
  have u16 : ¬ P 22 := fun opp => c44 opp u11
  have u17 : ¬ P 23 := fun opp => c46 opp u11
  have u18 : ¬ P 352 := fun opp => c1157 opp u17 u12
  have u19 : ¬ P 348 := fun opp => c1177 opp u17 u12
  have u20 : ¬ P 8 := fun opp => c17 opp u13
  have u21 : ¬ P 12 := fun opp => c25 opp u14
  have u22 : ¬ P 13 := fun opp => c28 opp u14
  have u23 : ¬ P 252 := fun opp => c1582 opp u22 u15
  have u24 : ¬ P 248 := fun opp => c1598 opp u22 u15
  have u25 : ¬ P 21 := fun opp => c43 opp u16
  have u26 : ¬ P 340 := fun opp => c1210 opp u25 u17
  have u27 : ¬ P 336 := fun opp => c1221 opp u25 u17
  have u28 : ¬ P 7 := fun opp => c15 opp u20
  have u29 : ¬ P 11 := fun opp => c23 opp u21
  have u30 : ¬ P 240 := fun opp => c1641 opp u29 u22
  have u31 : ¬ P 236 := fun opp => c1667 opp u29 u22
  have u32 : ¬ P 20 := fun opp => c41 opp u25
  have u33 : ¬ P 351 := fun opp => c1159 opp u25 u12
  have u34 : ¬ P 344 := fun opp => c1196 opp u25 u12
  have u35 : ¬ P 10 := fun opp => c20 opp u29
  have u36 : ¬ P 251 := fun opp => c1584 opp u29 u15
  have u37 : ¬ P 244 := fun opp => c1618 opp u29 u15
  have u38 : ¬ P 337 := fun opp => c531 opp u32 u25 u17 u12 u8
  have u39 : ¬ P 349 := fun opp => c549 opp u32 u25 u17 u12 u8
  have u40 : ¬ P 353 := fun opp => c555 opp u32 u25 u17 u12 u8
  have u41 : ¬ P 347 := fun opp => c1179 opp u32 u12
  have u42 : ¬ P 343 := fun opp => c1198 opp u32 u12
  have u43 : ¬ P 345 := fun opp => c543 opp u32 u25 u17 u12 u8
  have u44 : ¬ P 339 := fun opp => c1212 opp u32 u17
  have u45 : ¬ P 335 := fun opp => c1223 opp u32 u17
  have u46 : ¬ P 341 := fun opp => c537 opp u32 u25 u17 u12 u8
  have u47 : ¬ P 247 := fun opp => c1600 opp u35 u15
  have u48 : ¬ P 243 := fun opp => c1620 opp u35 u15
  have u49 : ¬ P 237 := fun opp => c376 opp u35 u29 u22 u15 u8
  have u50 : ¬ P 241 := fun opp => c382 opp u35 u29 u22 u15 u8
  have u51 : ¬ P 245 := fun opp => c388 opp u35 u29 u22 u15 u8
  have u52 : ¬ P 249 := fun opp => c394 opp u35 u29 u22 u15 u8
  have u53 : ¬ P 253 := fun opp => c400 opp u35 u29 u22 u15 u8
  have u54 : ¬ P 239 := fun opp => c1643 opp u35 u22
  have u55 : ¬ P 235 := fun opp => c1669 opp u35 u22
  have u56 : ¬ P 254 := fun opp => c2939 opp arg0
  have u57 : P 58 := Classical.byContradiction fun opp => c2942 opp arg0
  have u58 : ¬ P 350 := fun opp => c755 opp u57
  have u59 : ¬ P 354 := fun opp => c1142 opp u57 u8
  have u60 : ¬ P 346 := fun opp => c1180 opp u57 u12
  have u61 : ¬ P 250 := fun opp => c1588 opp u57 u28
  have u62 : ¬ P 246 := fun opp => c2653 opp u57 u28 u15
  have u63 : ¬ P 242 := fun opp => c2666 opp u57 u28 u22
  have u64 : P 238 := Classical.byContradiction fun opp => c371 u55 u31 u49 opp u54 u30 u50 u63 u48 u37 u51 u62 u47 u24 u52 u61 u36 u23 u53 u56
  have u65 : ¬ P 338 := fun opp => c759 opp u64
  have u66 : ¬ P 342 := fun opp => c1199 opp u64 u32
  exact c526 u45 u27 u38 u65 u44 u26 u46 u66 u42 u34 u43 u60 u41 u19 u39 u58 u33 u18 u40 u59

private theorem r2944 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c60 : C60 P)
    : C2944 P := by
  intro arg0
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  exact c60 u0 arg0

private theorem r2946 (P : Nat → Prop)
    (c756 : C756 P)
    (c755 : C755 P)
    (c52 : C52 P)
    (c57 : C57 P)
    (c36 : C36 P)
    (c47 : C47 P)
    (c51 : C51 P)
    (c1142 : C1142 P)
    (c30 : C30 P)
    (c35 : C35 P)
    (c44 : C44 P)
    (c46 : C46 P)
    (c1157 : C1157 P)
    (c1177 : C1177 P)
    (c1180 : C1180 P)
    (c16 : C16 P)
    (c25 : C25 P)
    (c28 : C28 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c43 : C43 P)
    (c1210 : C1210 P)
    (c1221 : C1221 P)
    (c15 : C15 P)
    (c23 : C23 P)
    (c1641 : C1641 P)
    (c1667 : C1667 P)
    (c41 : C41 P)
    (c1159 : C1159 P)
    (c1196 : C1196 P)
    (c1588 : C1588 P)
    (c2635 : C2635 P)
    (c2653 : C2653 P)
    (c2666 : C2666 P)
    (c20 : C20 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c531 : C531 P)
    (c555 : C555 P)
    (c1179 : C1179 P)
    (c1198 : C1198 P)
    (c543 : C543 P)
    (c1212 : C1212 P)
    (c1223 : C1223 P)
    (c537 : C537 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c376 : C376 P)
    (c382 : C382 P)
    (c388 : C388 P)
    (c394 : C394 P)
    (c400 : C400 P)
    (c1643 : C1643 P)
    (c1669 : C1669 P)
    (c371 : C371 P)
    (c759 : C759 P)
    (c1199 : C1199 P)
    (c526 : C526 P)
    : C2946 P := by
  intro arg0 arg1
  have u0 : ¬ P 349 := fun opp => c756 opp arg1
  have u1 : ¬ P 350 := fun opp => c755 opp arg1
  have u2 : ¬ P 27 := fun opp => c52 opp arg0
  have u3 : ¬ P 30 := fun opp => c57 opp arg0
  have u4 : ¬ P 17 := fun opp => c36 opp u2
  have u5 : ¬ P 24 := fun opp => c47 opp u2
  have u6 : ¬ P 26 := fun opp => c51 opp u2
  have u7 : ¬ P 354 := fun opp => c1142 opp arg1 u3
  have u8 : ¬ P 14 := fun opp => c30 opp u4
  have u9 : ¬ P 16 := fun opp => c35 opp u4
  have u10 : ¬ P 22 := fun opp => c44 opp u5
  have u11 : ¬ P 23 := fun opp => c46 opp u5
  have u12 : ¬ P 352 := fun opp => c1157 opp u11 u6
  have u13 : ¬ P 348 := fun opp => c1177 opp u11 u6
  have u14 : ¬ P 346 := fun opp => c1180 opp arg1 u6
  have u15 : ¬ P 8 := fun opp => c16 opp u8
  have u16 : ¬ P 12 := fun opp => c25 opp u8
  have u17 : ¬ P 13 := fun opp => c28 opp u8
  have u18 : ¬ P 252 := fun opp => c1582 opp u17 u9
  have u19 : ¬ P 248 := fun opp => c1598 opp u17 u9
  have u20 : ¬ P 21 := fun opp => c43 opp u10
  have u21 : ¬ P 340 := fun opp => c1210 opp u20 u11
  have u22 : ¬ P 336 := fun opp => c1221 opp u20 u11
  have u23 : ¬ P 7 := fun opp => c15 opp u15
  have u24 : ¬ P 11 := fun opp => c23 opp u16
  have u25 : ¬ P 240 := fun opp => c1641 opp u24 u17
  have u26 : ¬ P 236 := fun opp => c1667 opp u24 u17
  have u27 : ¬ P 20 := fun opp => c41 opp u20
  have u28 : ¬ P 351 := fun opp => c1159 opp u20 u6
  have u29 : ¬ P 344 := fun opp => c1196 opp u20 u6
  have u30 : ¬ P 250 := fun opp => c1588 opp arg1 u23
  have u31 : ¬ P 254 := fun opp => c2635 opp arg1 u23 u3
  have u32 : ¬ P 246 := fun opp => c2653 opp arg1 u23 u9
  have u33 : ¬ P 242 := fun opp => c2666 opp arg1 u23 u17
  have u34 : ¬ P 10 := fun opp => c20 opp u24
  have u35 : ¬ P 251 := fun opp => c1584 opp u24 u9
  have u36 : ¬ P 244 := fun opp => c1618 opp u24 u9
  have u37 : ¬ P 337 := fun opp => c531 opp u27 u20 u11 u6 u3
  have u38 : ¬ P 353 := fun opp => c555 opp u27 u20 u11 u6 u3
  have u39 : ¬ P 347 := fun opp => c1179 opp u27 u6
  have u40 : ¬ P 343 := fun opp => c1198 opp u27 u6
  have u41 : ¬ P 345 := fun opp => c543 opp u27 u20 u11 u6 u3
  have u42 : ¬ P 339 := fun opp => c1212 opp u27 u11
  have u43 : ¬ P 335 := fun opp => c1223 opp u27 u11
  have u44 : ¬ P 341 := fun opp => c537 opp u27 u20 u11 u6 u3
  have u45 : ¬ P 247 := fun opp => c1600 opp u34 u9
  have u46 : ¬ P 243 := fun opp => c1620 opp u34 u9
  have u47 : ¬ P 237 := fun opp => c376 opp u34 u24 u17 u9 u3
  have u48 : ¬ P 241 := fun opp => c382 opp u34 u24 u17 u9 u3
  have u49 : ¬ P 245 := fun opp => c388 opp u34 u24 u17 u9 u3
  have u50 : ¬ P 249 := fun opp => c394 opp u34 u24 u17 u9 u3
  have u51 : ¬ P 253 := fun opp => c400 opp u34 u24 u17 u9 u3
  have u52 : ¬ P 239 := fun opp => c1643 opp u34 u17
  have u53 : ¬ P 235 := fun opp => c1669 opp u34 u17
  have u54 : P 238 := Classical.byContradiction fun opp => c371 u53 u26 u47 opp u52 u25 u48 u33 u46 u36 u49 u32 u45 u19 u50 u30 u35 u18 u51 u31
  have u55 : ¬ P 338 := fun opp => c759 opp u54
  have u56 : ¬ P 342 := fun opp => c1199 opp u54 u27
  exact c526 u43 u22 u37 u55 u42 u21 u44 u56 u40 u29 u41 u14 u39 u13 u0 u1 u28 u12 u38 u7

private theorem r2947 (P : Nat → Prop)
    (c1552 : C1552 P)
    (c1553 : C1553 P)
    : C2947 P := by
  intro arg0 arg1
  have u0 : ¬ P 15 := fun opp => c1552 arg1 arg0 opp
  exact c1553 arg1 arg0 u0

private theorem r2948 (P : Nat → Prop)
    (c1554 : C1554 P)
    (c1555 : C1555 P)
    : C2948 P := by
  intro arg0 arg1
  have u0 : ¬ P 15 := fun opp => c1554 arg1 arg0 opp
  exact c1555 arg1 arg0 u0

private theorem r2949 (P : Nat → Prop)
    (c20 : C20 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1561 : C1561 P)
    (c1572 : C1572 P)
    (c1580 : C1580 P)
    (c1595 : C1595 P)
    (c1615 : C1615 P)
    (c1638 : C1638 P)
    (c2947 : C2947 P)
    (c371 : C371 P)
    (c2948 : C2948 P)
    : C2949 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u0 : ¬ P 10 := fun opp => c20 opp arg8
  have u1 : ¬ P 235 := fun opp => c1669 opp u0 arg11
  have u2 : ¬ P 239 := fun opp => c1643 opp u0 arg11
  have u3 : ¬ P 236 := fun opp => c1667 opp arg8 arg11
  have u4 : ¬ P 240 := fun opp => c1641 opp arg8 arg11
  have u5 : P 30 := Classical.byContradiction fun opp => c1561 arg0 arg12 opp
  have u6 : ¬ P 254 := fun opp => c1572 opp u5 arg11
  have u7 : ¬ P 253 := fun opp => c1580 opp u5 arg11
  have u8 : ¬ P 249 := fun opp => c1595 opp u5 arg11
  have u9 : ¬ P 245 := fun opp => c1615 opp u5 arg8
  have u10 : ¬ P 241 := fun opp => c1638 opp u5 arg8
  have u11 : ¬ P 238 := fun opp => c2947 opp arg0
  have u12 : P 237 := Classical.byContradiction fun opp => c371 u1 u3 opp u11 u2 u4 u10 arg5 arg1 arg3 u9 arg6 arg2 arg9 u8 arg7 arg4 arg10 u7 u6
  exact c2948 u12 arg0

private theorem r2951 (P : Nat → Prop)
    (c47 : C47 P)
    (c2926 : C2926 P)
    (c44 : C44 P)
    (c41 : C41 P)
    (c43 : C43 P)
    : C2951 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 24 := fun opp => c47 opp arg0
  have u1 : P 20 := Classical.byContradiction fun opp => c2926 arg0 arg2 opp arg1 arg3
  have u2 : ¬ P 22 := fun opp => c44 opp u0
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u1 opp
  exact c43 u3 u2

private theorem r2952 (P : Nat → Prop)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2946 : C2946 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c58 : C58 P)
    (c28 : C28 P)
    (c35 : C35 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c15 : C15 P)
    (c1588 : C1588 P)
    (c2653 : C2653 P)
    (c2666 : C2666 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c2949 : C2949 P)
    (c2951 : C2951 P)
    (c1861 : C1861 P)
    (c1826 : C1826 P)
    (c1831 : C1831 P)
    (c1838 : C1838 P)
    (c1816 : C1816 P)
    (c1846 : C1846 P)
    (c1872 : C1872 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c1859 : C1859 P)
    (c1865 : C1865 P)
    (c1841 : C1841 P)
    (c1879 : C1879 P)
    (c1853 : C1853 P)
    (c1908 : C1908 P)
    (c1910 : C1910 P)
    (c1890 : C1890 P)
    (c1892 : C1892 P)
    (c1886 : C1886 P)
    (c2932 : C2932 P)
    (c1549 : C1549 P)
    (c1882 : C1882 P)
    (c278 : C278 P)
    (c1903 : C1903 P)
    (c2260 : C2260 P)
    (c2256 : C2256 P)
    (c2245 : C2245 P)
    (c2241 : C2241 P)
    (c2228 : C2228 P)
    (c2222 : C2222 P)
    (c2211 : C2211 P)
    (c2203 : C2203 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c2267 : C2267 P)
    (c2272 : C2272 P)
    (c123 : C123 P)
    : C2952 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 14 := fun opp => c30 opp arg1
  have u1 : ¬ P 8 := fun opp => c16 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : P 31 := Classical.byContradiction fun opp => c2946 opp arg2
  have u5 : ¬ P 12 := fun opp => c25 opp u0
  have u6 : ¬ P 11 := fun opp => c23 opp u5
  have u7 : ¬ P 10 := fun opp => c20 opp u6
  have u8 : P 32 := Classical.byContradiction fun opp => c58 u4 opp
  have u9 : ¬ P 13 := fun opp => c28 opp u0
  have u10 : ¬ P 16 := fun opp => c35 opp arg1
  have u11 : ¬ P 252 := fun opp => c1582 opp u9 u10
  have u12 : ¬ P 248 := fun opp => c1598 opp u9 u10
  have u13 : ¬ P 7 := fun opp => c15 opp u1
  have u14 : ¬ P 250 := fun opp => c1588 opp arg2 u13
  have u15 : ¬ P 246 := fun opp => c2653 opp arg2 u13 u10
  have u16 : ¬ P 242 := fun opp => c2666 opp arg2 u13 u9
  have u17 : ¬ P 251 := fun opp => c1584 opp u6 u10
  have u18 : ¬ P 244 := fun opp => c1618 opp u6 u10
  have u19 : ¬ P 247 := fun opp => c1600 opp u7 u10
  have u20 : ¬ P 243 := fun opp => c1620 opp u7 u10
  have u21 : ¬ P 257 := fun opp => c2949 opp u20 u19 u18 u17 u16 u15 u14 u6 u12 u11 u9 u8
  have u22 : P 27 := Classical.byContradiction fun opp => c2951 opp u21 u7 u4
  have u23 : ¬ P 186 := fun opp => c1861 opp u22 u2
  have u24 : ¬ P 193 := fun opp => c1826 opp u22 u1
  have u25 : ¬ P 192 := fun opp => c1831 opp u1 arg1
  have u26 : ¬ P 191 := fun opp => c1838 opp u2 arg1
  have u27 : ¬ P 194 := fun opp => c1816 opp u22 u1
  have u28 : ¬ P 189 := fun opp => c1846 opp u22 u1
  have u29 : ¬ P 184 := fun opp => c1872 opp u2 arg1
  have u30 : ¬ P 5 := fun opp => c11 opp u2
  have u31 : ¬ P 4 := fun opp => c8 opp u30
  have u32 : ¬ P 187 := fun opp => c1859 opp u31 arg1
  have u33 : ¬ P 185 := fun opp => c1865 opp u22 u2
  have u34 : ¬ P 190 := fun opp => c1841 opp u22 u1
  have u35 : ¬ P 183 := fun opp => c1879 opp u31 arg1
  have u36 : ¬ P 188 := fun opp => c1853 opp u1 arg1
  have u37 : ¬ P 176 := fun opp => c1908 opp u2 u1
  have u38 : ¬ P 175 := fun opp => c1910 opp u31 u1
  have u39 : ¬ P 180 := fun opp => c1890 opp u2 u1
  have u40 : ¬ P 179 := fun opp => c1892 opp u31 u1
  have u41 : ¬ P 181 := fun opp => c1886 opp u22 u2
  have u42 : P 258 := Classical.byContradiction fun opp => c2932 arg1 opp u7 u21 u4
  have u43 : ¬ P 178 := fun opp => c1549 u42 opp u3
  have u44 : ¬ P 182 := fun opp => c1882 opp u22 u2
  have u45 : P 177 := Classical.byContradiction fun opp => c278 u38 u37 opp u43 u40 u39 u41 u44 u35 u29 u33 u23 u32 u36 u28 u34 u26 u25 u24 u27
  have u46 : P 22 := Classical.byContradiction fun opp => c1903 u45 u4 opp
  have u47 : ¬ P 81 := fun opp => c2260 opp u46 u3
  have u48 : ¬ P 82 := fun opp => c2256 opp u46 u3
  have u49 : ¬ P 85 := fun opp => c2245 opp u46 u3
  have u50 : ¬ P 86 := fun opp => c2241 opp u46 u3
  have u51 : ¬ P 89 := fun opp => c2228 opp u46 u2
  have u52 : ¬ P 90 := fun opp => c2222 opp u46 u2
  have u53 : ¬ P 93 := fun opp => c2211 opp u46 u2
  have u54 : ¬ P 94 := fun opp => c2203 opp u46 u2
  have u55 : ¬ P 2 := fun opp => c5 opp u3
  have u56 : ¬ P 1 := fun opp => c3 opp u55
  have u57 : ¬ P 0 := fun opp => c1 opp u56
  have u58 : ¬ P 75 := fun opp => c2281 opp u57 u2
  have u59 : ¬ P 79 := fun opp => c2265 opp u57 u2
  have u60 : ¬ P 83 := fun opp => c2253 opp u57 u5
  have u61 : ¬ P 87 := fun opp => c2238 opp u57 u5
  have u62 : ¬ P 84 := fun opp => c2251 opp u3 u5
  have u63 : ¬ P 91 := fun opp => c2217 opp u3 u5
  have u64 : ¬ P 76 := fun opp => c2279 opp u3 u2
  have u65 : ¬ P 80 := fun opp => c2263 opp u3 u2
  have u66 : ¬ P 88 := fun opp => c2235 opp u2 u5
  have u67 : ¬ P 92 := fun opp => c2214 opp u2 u5
  have u68 : ¬ P 78 := fun opp => c2267 opp arg2 arg0
  have u69 : ¬ P 77 := fun opp => c2272 opp arg2 arg0
  exact c123 u58 u64 u69 u68 u59 u65 u47 u48 u60 u62 u49 u50 u61 u66 u51 u52 u63 u67 u53 u54

private theorem r2953 (P : Nat → Prop)
    (c2946 : C2946 P)
    (c58 : C58 P)
    (c30 : C30 P)
    (c35 : C35 P)
    (c16 : C16 P)
    (c25 : C25 P)
    (c28 : C28 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c13 : C13 P)
    (c15 : C15 P)
    (c1890 : C1890 P)
    (c1908 : C1908 P)
    (c1831 : C1831 P)
    (c1853 : C1853 P)
    (c23 : C23 P)
    (c2214 : C2214 P)
    (c2235 : C2235 P)
    (c6 : C6 P)
    (c11 : C11 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c1838 : C1838 P)
    (c1872 : C1872 P)
    (c1588 : C1588 P)
    (c2653 : C2653 P)
    (c2666 : C2666 P)
    (c20 : C20 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c5 : C5 P)
    (c2217 : C2217 P)
    (c2251 : C2251 P)
    (c8 : C8 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c3 : C3 P)
    (c1859 : C1859 P)
    (c1879 : C1879 P)
    (c1892 : C1892 P)
    (c1910 : C1910 P)
    (c1 : C1 P)
    (c2238 : C2238 P)
    (c2253 : C2253 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2949 : C2949 P)
    (c2932 : C2932 P)
    (c1549 : C1549 P)
    (c2951 : C2951 P)
    (c1816 : C1816 P)
    (c1826 : C1826 P)
    (c1841 : C1841 P)
    (c1846 : C1846 P)
    (c1861 : C1861 P)
    (c1865 : C1865 P)
    (c1882 : C1882 P)
    (c1886 : C1886 P)
    (c278 : C278 P)
    (c1903 : C1903 P)
    (c2203 : C2203 P)
    (c2211 : C2211 P)
    (c2222 : C2222 P)
    (c2228 : C2228 P)
    (c2241 : C2241 P)
    (c2245 : C2245 P)
    (c2256 : C2256 P)
    (c2260 : C2260 P)
    (c2952 : C2952 P)
    (c2266 : C2266 P)
    (c2271 : C2271 P)
    (c123 : C123 P)
    : C2953 P := by
  intro arg0 arg1
  have u0 : P 31 := Classical.byContradiction fun opp => c2946 opp arg1
  have u1 : P 32 := Classical.byContradiction fun opp => c58 u0 opp
  have u2 : ¬ P 14 := fun opp => c30 opp arg0
  have u3 : ¬ P 16 := fun opp => c35 opp arg0
  have u4 : ¬ P 8 := fun opp => c16 opp u2
  have u5 : ¬ P 12 := fun opp => c25 opp u2
  have u6 : ¬ P 13 := fun opp => c28 opp u2
  have u7 : ¬ P 252 := fun opp => c1582 opp u6 u3
  have u8 : ¬ P 248 := fun opp => c1598 opp u6 u3
  have u9 : ¬ P 6 := fun opp => c13 opp u4
  have u10 : ¬ P 7 := fun opp => c15 opp u4
  have u11 : ¬ P 180 := fun opp => c1890 opp u9 u4
  have u12 : ¬ P 176 := fun opp => c1908 opp u9 u4
  have u13 : ¬ P 192 := fun opp => c1831 opp u4 arg0
  have u14 : ¬ P 188 := fun opp => c1853 opp u4 arg0
  have u15 : ¬ P 11 := fun opp => c23 opp u5
  have u16 : ¬ P 92 := fun opp => c2214 opp u9 u5
  have u17 : ¬ P 88 := fun opp => c2235 opp u9 u5
  have u18 : ¬ P 3 := fun opp => c6 opp u9
  have u19 : ¬ P 5 := fun opp => c11 opp u9
  have u20 : ¬ P 80 := fun opp => c2263 opp u18 u9
  have u21 : ¬ P 76 := fun opp => c2279 opp u18 u9
  have u22 : ¬ P 191 := fun opp => c1838 opp u9 arg0
  have u23 : ¬ P 184 := fun opp => c1872 opp u9 arg0
  have u24 : ¬ P 250 := fun opp => c1588 opp arg1 u10
  have u25 : ¬ P 246 := fun opp => c2653 opp arg1 u10 u3
  have u26 : ¬ P 242 := fun opp => c2666 opp arg1 u10 u6
  have u27 : ¬ P 10 := fun opp => c20 opp u15
  have u28 : ¬ P 251 := fun opp => c1584 opp u15 u3
  have u29 : ¬ P 244 := fun opp => c1618 opp u15 u3
  have u30 : ¬ P 2 := fun opp => c5 opp u18
  have u31 : ¬ P 91 := fun opp => c2217 opp u18 u5
  have u32 : ¬ P 84 := fun opp => c2251 opp u18 u5
  have u33 : ¬ P 4 := fun opp => c8 opp u19
  have u34 : ¬ P 247 := fun opp => c1600 opp u27 u3
  have u35 : ¬ P 243 := fun opp => c1620 opp u27 u3
  have u36 : ¬ P 1 := fun opp => c3 opp u30
  have u37 : ¬ P 187 := fun opp => c1859 opp u33 arg0
  have u38 : ¬ P 183 := fun opp => c1879 opp u33 arg0
  have u39 : ¬ P 179 := fun opp => c1892 opp u33 u4
  have u40 : ¬ P 175 := fun opp => c1910 opp u33 u4
  have u41 : ¬ P 0 := fun opp => c1 opp u36
  have u42 : ¬ P 87 := fun opp => c2238 opp u41 u5
  have u43 : ¬ P 83 := fun opp => c2253 opp u41 u5
  have u44 : ¬ P 79 := fun opp => c2265 opp u41 u9
  have u45 : ¬ P 75 := fun opp => c2281 opp u41 u9
  have u46 : ¬ P 257 := fun opp => c2949 opp u35 u34 u29 u28 u26 u25 u24 u15 u8 u7 u6 u1
  have u47 : P 258 := Classical.byContradiction fun opp => c2932 arg0 opp u27 u46 u0
  have u48 : ¬ P 178 := fun opp => c1549 u47 opp u18
  have u49 : P 27 := Classical.byContradiction fun opp => c2951 opp u46 u27 u0
  have u50 : ¬ P 194 := fun opp => c1816 opp u49 u4
  have u51 : ¬ P 193 := fun opp => c1826 opp u49 u4
  have u52 : ¬ P 190 := fun opp => c1841 opp u49 u4
  have u53 : ¬ P 189 := fun opp => c1846 opp u49 u4
  have u54 : ¬ P 186 := fun opp => c1861 opp u49 u9
  have u55 : ¬ P 185 := fun opp => c1865 opp u49 u9
  have u56 : ¬ P 182 := fun opp => c1882 opp u49 u9
  have u57 : ¬ P 181 := fun opp => c1886 opp u49 u9
  have u58 : P 177 := Classical.byContradiction fun opp => c278 u40 u12 opp u48 u39 u11 u57 u56 u38 u23 u55 u54 u37 u14 u53 u52 u22 u13 u51 u50
  have u59 : P 22 := Classical.byContradiction fun opp => c1903 u58 u0 opp
  have u60 : ¬ P 94 := fun opp => c2203 opp u59 u9
  have u61 : ¬ P 93 := fun opp => c2211 opp u59 u9
  have u62 : ¬ P 90 := fun opp => c2222 opp u59 u9
  have u63 : ¬ P 89 := fun opp => c2228 opp u59 u9
  have u64 : ¬ P 86 := fun opp => c2241 opp u59 u18
  have u65 : ¬ P 85 := fun opp => c2245 opp u59 u18
  have u66 : ¬ P 82 := fun opp => c2256 opp u59 u18
  have u67 : ¬ P 81 := fun opp => c2260 opp u59 u18
  have u68 : P 9 := Classical.byContradiction fun opp => c2952 opp arg0 arg1
  have u69 : ¬ P 78 := fun opp => c2266 opp arg1 u68
  have u70 : ¬ P 77 := fun opp => c2271 opp arg1 u68
  exact c123 u45 u21 u70 u69 u44 u20 u67 u66 u43 u32 u65 u64 u42 u17 u63 u62 u31 u16 u61 u60

private theorem r2954 (P : Nat → Prop)
    (c2141 : C2141 P)
    (c2125 : C2125 P)
    (c2064 : C2064 P)
    (c2070 : C2070 P)
    (c2088 : C2088 P)
    (c2107 : C2107 P)
    (c2122 : C2122 P)
    (c185 : C185 P)
    : C2954 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u0 : ¬ P 116 := fun opp => c2141 opp arg13 arg11
  have u1 : ¬ P 120 := fun opp => c2125 opp arg13 arg11
  have u2 : ¬ P 134 := fun opp => c2064 opp arg0 arg11
  have u3 : ¬ P 133 := fun opp => c2070 opp arg0 arg11
  have u4 : ¬ P 129 := fun opp => c2088 opp arg0 arg11
  have u5 : ¬ P 125 := fun opp => c2107 opp arg0 arg13
  have u6 : ¬ P 121 := fun opp => c2122 opp arg0 arg13
  exact c185 arg1 u0 arg12 arg14 arg2 u1 u6 arg3 arg6 arg4 u5 arg8 arg7 arg9 u4 arg15 arg5 arg10 u3 u2

private theorem r2956 (P : Nat → Prop)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1580 : C1580 P)
    (c1595 : C1595 P)
    (c1615 : C1615 P)
    (c1638 : C1638 P)
    (c371 : C371 P)
    : C2956 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16
  have u0 : ¬ P 236 := fun opp => c1667 opp arg16 arg15
  have u1 : ¬ P 240 := fun opp => c1641 opp arg16 arg15
  have u2 : ¬ P 253 := fun opp => c1580 opp arg0 arg15
  have u3 : ¬ P 249 := fun opp => c1595 opp arg0 arg15
  have u4 : ¬ P 245 := fun opp => c1615 opp arg0 arg16
  have u5 : ¬ P 241 := fun opp => c1638 opp arg0 arg16
  exact c371 arg13 u0 arg2 arg3 arg14 u1 u5 arg11 arg4 arg5 u4 arg10 arg6 arg7 u3 arg12 arg8 arg9 u2 arg1

private theorem r2957 (P : Nat → Prop)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c2956 : C2956 P)
    (c382 : C382 P)
    (c388 : C388 P)
    (c394 : C394 P)
    (c400 : C400 P)
    (c371 : C371 P)
    : C2957 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u0 : ¬ P 235 := fun opp => c1669 opp arg15 arg13
  have u1 : ¬ P 239 := fun opp => c1643 opp arg15 arg13
  have u2 : ¬ P 236 := fun opp => c1667 opp arg14 arg13
  have u3 : ¬ P 240 := fun opp => c1641 opp arg14 arg13
  have u4 : ¬ P 30 := fun opp => c2956 opp arg0 arg1 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 u0 u1 arg13 arg14
  have u5 : ¬ P 241 := fun opp => c382 opp arg15 arg14 arg13 arg2 u4
  have u6 : ¬ P 245 := fun opp => c388 opp arg15 arg14 arg13 arg2 u4
  have u7 : ¬ P 249 := fun opp => c394 opp arg15 arg14 arg13 arg2 u4
  have u8 : ¬ P 253 := fun opp => c400 opp arg15 arg14 arg13 arg2 u4
  exact c371 u0 u2 arg1 arg3 u1 u3 u5 arg11 arg4 arg5 u6 arg10 arg6 arg7 u7 arg12 arg8 arg9 u8 arg0

private theorem r2959 (P : Nat → Prop)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c2957 : C2957 P)
    (c2956 : C2956 P)
    (c34 : C34 P)
    (c50 : C50 P)
    : C2959 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14
  have u0 : ¬ P 235 := fun opp => c1669 opp arg14 arg12
  have u1 : ¬ P 239 := fun opp => c1643 opp arg14 arg12
  have u2 : P 16 := Classical.byContradiction fun opp => c2957 arg9 arg1 opp arg0 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg10 arg11 arg12 arg13 arg14
  have u3 : ¬ P 30 := fun opp => c2956 opp arg9 arg1 arg0 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg10 arg11 u0 u1 arg12 arg13
  have u4 : P 26 := Classical.byContradiction fun opp => c34 u2 opp
  exact c50 u4 u3

private theorem r2960 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c36 : C36 P)
    (c53 : C53 P)
    (c34 : C34 P)
    (c908 : C908 P)
    (c922 : C922 P)
    (c924 : C924 P)
    (c930 : C930 P)
    (c941 : C941 P)
    (c942 : C942 P)
    (c946 : C946 P)
    (c952 : C952 P)
    (c953 : C953 P)
    (c888 : C888 P)
    (c901 : C901 P)
    (c903 : C903 P)
    (c2933 : C2933 P)
    : C2960 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 27 := Classical.byContradiction fun opp => c36 arg1 opp
  have u2 : P 28 := Classical.byContradiction fun opp => c53 u1 opp
  have u3 : ¬ P 16 := fun opp => c34 opp arg0
  have u4 : ¬ P 426 := fun opp => c908 opp u1 arg0
  have u5 : ¬ P 425 := fun opp => c922 opp u1 arg0
  have u6 : ¬ P 424 := fun opp => c924 opp u1 arg0
  have u7 : ¬ P 422 := fun opp => c930 opp u1 arg0
  have u8 : ¬ P 421 := fun opp => c941 opp u1 arg0
  have u9 : ¬ P 420 := fun opp => c942 opp u1 arg0
  have u10 : ¬ P 418 := fun opp => c946 opp u1 arg0
  have u11 : ¬ P 417 := fun opp => c952 opp u1 arg0
  have u12 : ¬ P 416 := fun opp => c953 opp u1 arg0
  have u13 : ¬ P 430 := fun opp => c888 opp u2 arg0
  have u14 : ¬ P 429 := fun opp => c901 opp u2 arg0
  have u15 : ¬ P 428 := fun opp => c903 opp u2 arg0
  exact c2933 arg1 u15 u14 u13 u12 u11 u10 u9 u8 u7 u6 u5 u4 u1 u3 u0

private theorem r2961 (P : Nat → Prop)
    (c1987 : C1987 P)
    (c1971 : C1971 P)
    (c1985 : C1985 P)
    (c1969 : C1969 P)
    (c1946 : C1946 P)
    (c1960 : C1960 P)
    (c1928 : C1928 P)
    (c1958 : C1958 P)
    (c1925 : C1925 P)
    (c1943 : C1943 P)
    (c247 : C247 P)
    : C2961 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u0 : ¬ P 155 := fun opp => c1987 opp arg13 arg7
  have u1 : ¬ P 159 := fun opp => c1971 opp arg13 arg7
  have u2 : ¬ P 156 := fun opp => c1985 opp arg11 arg7
  have u3 : ¬ P 160 := fun opp => c1969 opp arg11 arg7
  have u4 : ¬ P 167 := fun opp => c1946 opp arg13 arg0
  have u5 : ¬ P 163 := fun opp => c1960 opp arg13 arg0
  have u6 : ¬ P 171 := fun opp => c1928 opp arg11 arg0
  have u7 : ¬ P 164 := fun opp => c1958 opp arg11 arg0
  have u8 : ¬ P 172 := fun opp => c1925 opp arg7 arg0
  have u9 : ¬ P 168 := fun opp => c1943 opp arg7 arg0
  exact c247 u0 u2 arg1 arg12 u1 u3 arg8 arg2 u5 u7 arg9 arg10 u4 u9 arg3 arg4 u6 u8 arg5 arg6

private theorem r2962 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c1011 : C1011 P)
    (c1004 : C1004 P)
    (c975 : C975 P)
    (c977 : C977 P)
    (c983 : C983 P)
    (c985 : C985 P)
    (c995 : C995 P)
    (c996 : C996 P)
    (c998 : C998 P)
    (c1002 : C1002 P)
    (c1003 : C1003 P)
    (c1005 : C1005 P)
    (c1009 : C1009 P)
    (c1010 : C1010 P)
    (c619 : C619 P)
    : C2962 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : ¬ P 395 := fun opp => c1011 opp arg6 arg3
  have u2 : ¬ P 399 := fun opp => c1004 opp arg6 arg3
  have u3 : ¬ P 412 := fun opp => c975 opp u0 arg3
  have u4 : ¬ P 410 := fun opp => c977 opp arg6 arg0
  have u5 : ¬ P 408 := fun opp => c983 opp arg6 arg0
  have u6 : ¬ P 406 := fun opp => c985 opp arg3 arg0
  have u7 : ¬ P 405 := fun opp => c995 opp arg3 arg0
  have u8 : ¬ P 404 := fun opp => c996 opp arg3 arg0
  have u9 : ¬ P 402 := fun opp => c998 opp arg3 arg0
  have u10 : ¬ P 401 := fun opp => c1002 opp arg3 arg0
  have u11 : ¬ P 400 := fun opp => c1003 opp arg3 arg0
  have u12 : ¬ P 398 := fun opp => c1005 opp arg3 arg0
  have u13 : ¬ P 397 := fun opp => c1009 opp arg3 arg0
  have u14 : ¬ P 396 := fun opp => c1010 opp arg3 arg0
  exact c619 u1 u14 u13 u12 u2 u11 u10 u9 arg1 u8 u7 u6 arg5 u5 arg8 u4 arg2 u3 arg7 arg4

private theorem r2963 (P : Nat → Prop)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2147 : C2147 P)
    (c2152 : C2152 P)
    (c2162 : C2162 P)
    (c2166 : C2166 P)
    (c2175 : C2175 P)
    (c2178 : C2178 P)
    (c2189 : C2189 P)
    (c154 : C154 P)
    : C2963 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u0 : ¬ P 96 := fun opp => c2198 opp arg10 arg9
  have u1 : ¬ P 100 := fun opp => c2190 opp arg10 arg9
  have u2 : ¬ P 114 := fun opp => c2147 opp arg0 arg9
  have u3 : ¬ P 113 := fun opp => c2152 opp arg0 arg9
  have u4 : ¬ P 110 := fun opp => c2162 opp arg0 arg9
  have u5 : ¬ P 109 := fun opp => c2166 opp arg0 arg9
  have u6 : ¬ P 106 := fun opp => c2175 opp arg0 arg10
  have u7 : ¬ P 105 := fun opp => c2178 opp arg0 arg10
  have u8 : ¬ P 101 := fun opp => c2189 opp arg0 arg10
  exact c154 arg1 u0 arg12 arg13 arg2 u1 u8 arg11 arg5 arg3 u7 u6 arg6 arg7 u5 u4 arg4 arg8 u3 u2

private theorem r2964 (P : Nat → Prop)
    (c984 : C984 P)
    (c976 : C976 P)
    (c997 : C997 P)
    (c2962 : C2962 P)
    : C2964 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : ¬ P 407 := fun opp => c984 opp arg6 arg1
  have u1 : ¬ P 411 := fun opp => c976 opp arg6 arg0
  have u2 : ¬ P 403 := fun opp => c997 opp arg6 arg0
  exact c2962 arg5 u2 u1 arg0 arg4 u0 arg1 arg2 arg3

theorem deriveD1 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
    (hB11 : B11 P)
    (hB12 : B12 P)
    (hB13 : B13 P)
    (hB14 : B14 P)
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
    (hB4 : B4 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB43 : B43 P)
    (hB44 : B44 P)
    (hB45 : B45 P)
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB5 : B5 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD0 : D0 P)
    : D1 P := by
  have c2926 := r2926 P hB0.c36 hB1.c47 hB24.c1084 hB24.c1096 hB24.c1098 hB24.c1113 hB0.c30 hB33.c1504 hB33.c1518 hB33.c1520 hB34.c1532 hB0.c44 hB25.c1127 hB25.c1138 hB23.c1073 hB24.c1082 hB24.c1087 hB24.c1093 hB25.c1140 hB25.c1129 hB0.c25 hB34.c1541 hB34.c1564 hB33.c1487 hB33.c1502 hB33.c1509 hB33.c1515 hB34.c1543 hB34.c1566 hB24.c1111 hB24.c1100 hB24.c1108 hB33.c1506 hB33.c1530 hB33.c1522 hB33.c1527 hB34.c1534 hB34.c1538 hB8.c402 hB16.c750 hB16.c751 hB24.c1085 hB24.c1114 hB24.c1119 hB12.c557
  have c2927 := r2927 P hB42.c1910 hB42.c1892 hB42.c1908 hB41.c1890 hB41.c1859 hB41.c1879 hB40.c1838 hB41.c1872 hB40.c1831 hB41.c1853 hB6.c278
  have c2928 := r2928 P hB1.c53 hB1.c55 hB20.c926 hB19.c885 hB20.c905 hB21.c955 hB20.c944 hB56.c2536 hB10.c495 hB19.c862 hB19.c874 hB14.c650
  have c2929 := r2929 P hB19.c861 hB19.c873 hB14.c650
  have c2930 := r2930 P hB1.c53 hB1.c55 hB20.c926 hB19.c885 hB20.c905 hB21.c955 hB20.c944 hB19.c882 hB0.c37 hB28.c1270 hB28.c1284 hB28.c1286 hB28.c1292 hB29.c1306 hB29.c1308 hB29.c1314 hB29.c1328 hB29.c1331 hB27.c1244 hB0.c39 hB27.c1251 hB28.c1263 hB28.c1264 hB29.c1310 hB29.c1334 hB27.c1247 hB28.c1266 hB28.c1288 c2928 c2929 hB10.c495 hB19.c860 hB19.c872 hB14.c650
  have c2932 := r2932 P hB0.c30 hB33.c1504 hB33.c1518 hB33.c1520 hB34.c1532 hB0.c25 hB34.c1541 hB34.c1564 hB33.c1487 hB33.c1502 hB33.c1509 hB33.c1515 hB34.c1543 hB34.c1566 hB33.c1522 hB33.c1527 hB34.c1534 hB34.c1538 hB33.c1506 hB33.c1530 hB8.c402
  have c2933 := r2933 P hB1.c53 hB1.c55 hB20.c926 hB19.c885 hB20.c905 hB21.c955 hB20.c944 hB19.c882 hB0.c37 hB28.c1270 hB28.c1284 hB28.c1286 hB28.c1292 hB29.c1306 hB29.c1308 hB29.c1314 hB29.c1328 hB29.c1331 hB27.c1244 c2930 hB0.c39 hB27.c1251 hB28.c1263 hB28.c1264 hB29.c1310 hB29.c1334 hB0.c13 hB27.c1247 hB28.c1266 hB28.c1288 hB0.c17 c2929 hB10.c495 hB19.c860 hB19.c872 hB14.c650
  have c2936 := r2936 P hB0.c40 hB0.c39 hB0.c33 hB0.c18 hB0.c17 hB0.c15 hB0.c37 hB0.c35 hB1.c55 hB1.c53 hB58.c2653 hD0.c2890
  have c2937 := r2937 P hB0.c40 hB0.c39 hB0.c33 hB0.c31 hB0.c28 hB0.c18 hB0.c17 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB48.c2183 hB48.c2173 hB0.c15 hB1.c55 hB1.c49 hB1.c48 hB1.c46 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB3.c159 hB0.c37 hB0.c35 hB0.c11 hB1.c53 hB1.c51 hB0.c8 hB5.c252 hB44.c1987 hB43.c1971 hB43.c1960 hB43.c1946 hB6.c276 hB5.c270 hB5.c264 hB5.c258 hB3.c162 hB3.c156 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB43.c1958 hB42.c1928 hB0.c25 hB0.c23 hB0.c20 hB43.c1943 hB42.c1925 hB44.c1985 hB43.c1969 hB0.c44 hB0.c43 hB0.c41 hB48.c2172 hB47.c2156 hB18.c822 hB42.c1932 hB43.c1947 hB47.c2146 hB48.c2174 hB48.c2184 hB60.c2723 hB3.c154 hB43.c1973 hB60.c2736 hB5.c247
  have c2938 := r2938 P hB1.c56 hB1.c55 hB1.c53 hB1.c49 hB1.c48 hB0.c44 hB1.c59 hB1.c58 hB0.c43 hB0.c41 hB12.c562 hB12.c574 hB12.c580 hB12.c583 hB24.c1114 hB12.c568 hB13.c586 hB16.c750 hD0.c2924 hB0.c40 hB0.c39 hB0.c33 hB0.c18 hB0.c17 hB0.c31 hB0.c28 hB0.c37 hB0.c35 hB35.c1582 hB35.c1598 hB0.c25 hB0.c23 hB36.c1641 hB37.c1667 hB35.c1584 hB35.c1618 hB0.c20 hB35.c1600 hB35.c1620 hB1.c57 hB8.c376 hB8.c382 hB8.c388 hB8.c394 hB8.c400 hB36.c1643 hB37.c1669 hB34.c1545 hD0.c2922 hD0.c2916 hD0.c2895 c2937 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB51.c2323 hB51.c2310 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB51.c2321 hB50.c2294 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB0.c15 hD0.c2918 c2936 hB2.c92 hB35.c1588 hB59.c2666 hB8.c371
  have c2939 := r2939 P hB1.c56 hB0.c40 hB0.c39 hB0.c33 hB0.c18 hB0.c17 hB0.c15 hB1.c55 hB1.c49 hB1.c48 hB0.c44 hB0.c43 hB1.c59 hB1.c58 hB1.c57 hB34.c1570 hB34.c1571 hB58.c2635 hD0.c2902
  have c2940 := r2940 P c2939 c2938 hB1.c59 hB1.c58 hD0.c2918 hB1.c56 c2937 hB0.c40 hB0.c39 hB0.c33 hB0.c31 hB0.c25 hB0.c18 hB0.c17 hB0.c13 hB1.c55 hB1.c49 hB1.c48 hB0.c44 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB3.c152 hB3.c146 hB3.c140 hB2.c134 hB2.c128 hB50.c2281 hB50.c2265 hB50.c2253 hB49.c2238 hB0.c11 hB52.c2349 hB51.c2333 hB0.c23 hB51.c2323 hB51.c2310 hB0.c43 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB4.c190 hB4.c214 hB4.c208 hB4.c202 hB4.c196 hB47.c2143 hB47.c2127 hB47.c2117 hB46.c2100 hB0.c28 hB48.c2183 hB48.c2173 hB0.c15 hB1.c46 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB3.c159 hB45.c2041 hB45.c2030 hB51.c2321 hB50.c2294 hB3.c162 hB3.c156 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB52.c2347 hB51.c2331 hB4.c224 hB4.c218 hB45.c2058 hB45.c2048 hB45.c2037 hB44.c2008 hB5.c245 hB5.c239 hB5.c233 hB5.c227 hB50.c2251 hB49.c2217 hB47.c2141 hB47.c2125 hB46.c2113 hB46.c2081 hB4.c221 hB51.c2308 hB50.c2292 hB50.c2279 hB50.c2263 hB0.c41 hB31.c1431 hB31.c1413 hB10.c469 hB10.c493 hB10.c487 hB10.c481 hB10.c475 hB30.c1391 hB30.c1370 hB48.c2172 hB47.c2156 hB49.c2235 hB49.c2214 hB30.c1389 hB30.c1357 hB46.c2095 hB46.c2075 hB0.c37 hB0.c35 hB30.c1368 hB30.c1354 hB31.c1428 hB31.c1411 hB44.c2023 hB44.c2004 hB1.c53 hB33.c1486 hB50.c2268 hD0.c2915 hD0.c2916 hB2.c92 hB29.c1338 hB48.c2185 hB61.c2784 hB61.c2790 hD0.c2895 hB2.c123 hB36.c1648 hB59.c2675 hB44.c1988 hB44.c2009 hB45.c2061 hB46.c2082 hB47.c2144 hB47.c2160 hB3.c154 hB47.c2129 hB4.c185 hB17.c770 hB45.c2042 hB59.c2674 hB4.c216 hB30.c1371 hB30.c1392 hB57.c2586 hB10.c464
  have c2941 := r2941 P hB1.c59 hB1.c58 c2939 c2938 hB1.c56 hB1.c55 hB1.c49 hB1.c48 hB0.c44 hB32.c1485 hD0.c2915 hB0.c40 hB0.c39 hB0.c33 hB0.c31 hB0.c25 hB61.c2785 hB49.c2240 hB0.c18 hB0.c17 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB3.c152 hB3.c146 hB3.c140 hB2.c134 hB2.c128 hB50.c2281 hB50.c2265 hB50.c2253 hB49.c2238 hB4.c190 hB4.c214 hB4.c208 hB4.c202 hB4.c196 hB47.c2143 hB47.c2127 hB47.c2117 hB46.c2100 hB0.c28 hB48.c2183 hB48.c2173 hB0.c15 hB1.c46 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB3.c159 hB45.c2041 hB45.c2030 hB3.c162 hB3.c156 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB4.c224 hB4.c218 hB45.c2058 hB45.c2048 hB45.c2037 hB44.c2008 hB5.c245 hB5.c239 hB5.c233 hB5.c227 hB50.c2251 hB49.c2217 hB47.c2141 hB47.c2125 hB46.c2113 hB46.c2081 hB4.c221 hB50.c2279 hB50.c2263 hB0.c43 hB0.c41 hB31.c1431 hB31.c1413 hB10.c469 hB10.c493 hB10.c487 hB10.c481 hB10.c475 hB30.c1391 hB30.c1370 hB48.c2172 hB47.c2156 hB49.c2235 hB49.c2214 hB30.c1389 hB30.c1357 hB46.c2095 hB46.c2075 hB0.c37 hB0.c35 hB30.c1368 hB30.c1354 hB31.c1428 hB31.c1411 hB44.c2023 hB44.c2004 hB29.c1338 hB48.c2185 hB62.c2797 hD0.c2895 hB2.c123 hB36.c1648 hB59.c2675 hB44.c1988 hB44.c2009 hB45.c2061 hB46.c2082 hB47.c2144 hB47.c2160 hB3.c154 hB47.c2129 hB4.c185 hB17.c770 hB45.c2042 hB59.c2674 hB4.c216 hB30.c1371 hB30.c1392 hB57.c2586 hB10.c464
  have c2942 := r2942 P c2939 c2938 hB1.c59 hB1.c58 hD0.c2918 hB1.c56 c2937 hB0.c40 hB0.c39 hB0.c33 hB0.c18 hB0.c17 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB0.c31 hB0.c25 hB0.c23 hB51.c2323 hB51.c2310 hB1.c55 hB1.c49 hB1.c48 hB0.c44 hB0.c43 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB51.c2321 hB50.c2294 hB0.c37 hB0.c20 hB9.c419 hB9.c413 hB34.c1566 hB34.c1543 hB9.c431 hB9.c425 hB34.c1532 hB33.c1520 hB9.c407 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB33.c1530 hB33.c1506 hB34.c1564 hB34.c1541 hB33.c1518 hB33.c1504 hB1.c53 c2940 hD0.c2902 hB32.c1485 hB49.c2240 hD0.c2915 c2941 hB2.c92 hD0.c2888 hB33.c1507 hB58.c2611 hB58.c2615 hB8.c402
  have c2943 := r2943 P hB1.c56 hB1.c59 hB0.c40 hB1.c55 hB1.c58 hB0.c39 hB1.c49 hB1.c53 hB1.c57 hB0.c33 hB0.c37 hB1.c48 hB1.c51 hB0.c18 hB0.c31 hB0.c35 hB0.c44 hB1.c46 hB25.c1157 hB26.c1177 hB0.c17 hB0.c25 hB0.c28 hB35.c1582 hB35.c1598 hB0.c43 hB26.c1210 hB27.c1221 hB0.c15 hB0.c23 hB36.c1641 hB37.c1667 hB0.c41 hB25.c1159 hB26.c1196 hB0.c20 hB35.c1584 hB35.c1618 hB11.c531 hB12.c549 hB12.c555 hB26.c1179 hB26.c1198 hB12.c543 hB26.c1212 hB27.c1223 hB11.c537 hB35.c1600 hB35.c1620 hB8.c376 hB8.c382 hB8.c388 hB8.c394 hB8.c400 hB36.c1643 hB37.c1669 c2939 c2942 hB16.c755 hB25.c1142 hB26.c1180 hB35.c1588 hB58.c2653 hB59.c2666 hB8.c371 hB16.c759 hB26.c1199 hB11.c526
  have c2944 := r2944 P c2943 hB1.c60
  have c2946 := r2946 P hB16.c756 hB16.c755 hB1.c52 hB1.c57 hB0.c36 hB1.c47 hB1.c51 hB25.c1142 hB0.c30 hB0.c35 hB0.c44 hB1.c46 hB25.c1157 hB26.c1177 hB26.c1180 hB0.c16 hB0.c25 hB0.c28 hB35.c1582 hB35.c1598 hB0.c43 hB26.c1210 hB27.c1221 hB0.c15 hB0.c23 hB36.c1641 hB37.c1667 hB0.c41 hB25.c1159 hB26.c1196 hB35.c1588 hB58.c2635 hB58.c2653 hB59.c2666 hB0.c20 hB35.c1584 hB35.c1618 hB11.c531 hB12.c555 hB26.c1179 hB26.c1198 hB12.c543 hB26.c1212 hB27.c1223 hB11.c537 hB35.c1600 hB35.c1620 hB8.c376 hB8.c382 hB8.c388 hB8.c394 hB8.c400 hB36.c1643 hB37.c1669 hB8.c371 hB16.c759 hB26.c1199 hB11.c526
  have c2947 := r2947 P hB34.c1552 hB34.c1553
  have c2948 := r2948 P hB34.c1554 hB34.c1555
  have c2949 := r2949 P hB0.c20 hB37.c1669 hB36.c1643 hB37.c1667 hB36.c1641 hB34.c1561 hB34.c1572 hB35.c1580 hB35.c1595 hB35.c1615 hB36.c1638 c2947 hB8.c371 c2948
  have c2951 := r2951 P hB1.c47 c2926 hB0.c44 hB0.c41 hB0.c43
  have c2952 := r2952 P hB0.c30 hB0.c16 hB0.c13 hB0.c6 c2946 hB0.c25 hB0.c23 hB0.c20 hB1.c58 hB0.c28 hB0.c35 hB35.c1582 hB35.c1598 hB0.c15 hB35.c1588 hB58.c2653 hB59.c2666 hB35.c1584 hB35.c1618 hB35.c1600 hB35.c1620 c2949 c2951 hB41.c1861 hB40.c1826 hB40.c1831 hB40.c1838 hB40.c1816 hB41.c1846 hB41.c1872 hB0.c11 hB0.c8 hB41.c1859 hB41.c1865 hB40.c1841 hB41.c1879 hB41.c1853 hB42.c1908 hB42.c1910 hB41.c1890 hB42.c1892 hB41.c1886 c2932 hB34.c1549 hB41.c1882 hB6.c278 hB42.c1903 hB50.c2260 hB50.c2256 hB49.c2245 hB49.c2241 hB49.c2228 hB49.c2222 hB49.c2211 hB48.c2203 hB0.c5 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB50.c2253 hB49.c2238 hB50.c2251 hB49.c2217 hB50.c2279 hB50.c2263 hB49.c2235 hB49.c2214 hB50.c2267 hB50.c2272 hB2.c123
  have c2953 := r2953 P c2946 hB1.c58 hB0.c30 hB0.c35 hB0.c16 hB0.c25 hB0.c28 hB35.c1582 hB35.c1598 hB0.c13 hB0.c15 hB41.c1890 hB42.c1908 hB40.c1831 hB41.c1853 hB0.c23 hB49.c2214 hB49.c2235 hB0.c6 hB0.c11 hB50.c2263 hB50.c2279 hB40.c1838 hB41.c1872 hB35.c1588 hB58.c2653 hB59.c2666 hB0.c20 hB35.c1584 hB35.c1618 hB0.c5 hB49.c2217 hB50.c2251 hB0.c8 hB35.c1600 hB35.c1620 hB0.c3 hB41.c1859 hB41.c1879 hB42.c1892 hB42.c1910 hB0.c1 hB49.c2238 hB50.c2253 hB50.c2265 hB50.c2281 c2949 c2932 hB34.c1549 c2951 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB6.c278 hB42.c1903 hB48.c2203 hB49.c2211 hB49.c2222 hB49.c2228 hB49.c2241 hB49.c2245 hB50.c2256 hB50.c2260 c2952 hB50.c2266 hB50.c2271 hB2.c123
  have c2954 := r2954 P hB47.c2141 hB47.c2125 hB45.c2064 hB45.c2070 hB46.c2088 hB46.c2107 hB47.c2122 hB4.c185
  have c2956 := r2956 P hB37.c1667 hB36.c1641 hB35.c1580 hB35.c1595 hB35.c1615 hB36.c1638 hB8.c371
  have c2957 := r2957 P hB37.c1669 hB36.c1643 hB37.c1667 hB36.c1641 c2956 hB8.c382 hB8.c388 hB8.c394 hB8.c400 hB8.c371
  have c2959 := r2959 P hB37.c1669 hB36.c1643 c2957 c2956 hB0.c34 hB1.c50
  have c2960 := r2960 P c2944 hB0.c36 hB1.c53 hB0.c34 hB20.c908 hB20.c922 hB20.c924 hB20.c930 hB20.c941 hB20.c942 hB21.c946 hB21.c952 hB21.c953 hB19.c888 hB20.c901 hB20.c903 c2933
  have c2961 := r2961 P hB44.c1987 hB43.c1971 hB44.c1985 hB43.c1969 hB43.c1946 hB43.c1960 hB42.c1928 hB43.c1958 hB42.c1925 hB43.c1943 hB5.c247
  have c2962 := r2962 P c2943 hB22.c1011 hB22.c1004 hB21.c975 hB21.c977 hB21.c983 hB21.c985 hB22.c995 hB22.c996 hB22.c998 hB22.c1002 hB22.c1003 hB22.c1005 hB22.c1009 hB22.c1010 hB13.c619
  have c2963 := r2963 P hB48.c2198 hB48.c2190 hB47.c2147 hB47.c2152 hB48.c2162 hB48.c2166 hB48.c2175 hB48.c2178 hB48.c2189 hB3.c154
  have c2964 := r2964 P hB21.c984 hB21.c976 hB22.c997 c2962
  exact ⟨c2926, c2927, c2928, c2929, c2930, c2932, c2933, c2936, c2937, c2938, c2939, c2940, c2941, c2942, c2943, c2944, c2946, c2947, c2948, c2949, c2951, c2952, c2953, c2954, c2956, c2957, c2959, c2960, c2961, c2962, c2963, c2964⟩
end E827Upper.Ordinary.RUP
