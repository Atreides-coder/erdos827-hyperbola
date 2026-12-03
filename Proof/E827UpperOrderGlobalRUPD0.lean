module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r2887 (P : Nat → Prop)
    (c36 : C36 P)
    (c1304 : C1304 P)
    (c1290 : C1290 P)
    (c1282 : C1282 P)
    (c1268 : C1268 P)
    (c38 : C38 P)
    (c1262 : C1262 P)
    (c1250 : C1250 P)
    (c1242 : C1242 P)
    (c1226 : C1226 P)
    (c940 : C940 P)
    (c929 : C929 P)
    (c921 : C921 P)
    (c907 : C907 P)
    (c900 : C900 P)
    (c887 : C887 P)
    (c881 : C881 P)
    (c863 : C863 P)
    (c1332 : C1332 P)
    (c1309 : C1309 P)
    (c35 : C35 P)
    (c1335 : C1335 P)
    (c1311 : C1311 P)
    (c954 : C954 P)
    (c943 : C943 P)
    (c51 : C51 P)
    (c956 : C956 P)
    (c945 : C945 P)
    (c40 : C40 P)
    (c906 : C906 P)
    (c927 : C927 P)
    (c886 : C886 P)
    (c925 : C925 P)
    (c883 : C883 P)
    (c904 : C904 P)
    (c1267 : C1267 P)
    (c1289 : C1289 P)
    (c1249 : C1249 P)
    (c1287 : C1287 P)
    (c1246 : C1246 P)
    (c1265 : C1265 P)
    (c650 : C650 P)
    (c729 : C729 P)
    (c730 : C730 P)
    (c495 : C495 P)
    : C2887 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 17 := fun opp => c36 opp arg4
  have u1 : ¬ P 321 := fun opp => c1304 opp arg1 u0
  have u2 : ¬ P 322 := fun opp => c1290 opp arg1 u0
  have u3 : ¬ P 325 := fun opp => c1282 opp arg1 u0
  have u4 : ¬ P 326 := fun opp => c1268 opp arg1 u0
  have u5 : ¬ P 18 := fun opp => c38 opp arg3
  have u6 : ¬ P 329 := fun opp => c1262 opp arg1 u5
  have u7 : ¬ P 330 := fun opp => c1250 opp arg1 u5
  have u8 : ¬ P 333 := fun opp => c1242 opp arg1 u5
  have u9 : ¬ P 334 := fun opp => c1226 opp arg1 u5
  have u10 : ¬ P 421 := fun opp => c940 opp arg1 arg4
  have u11 : ¬ P 422 := fun opp => c929 opp arg1 arg4
  have u12 : ¬ P 425 := fun opp => c921 opp arg1 arg4
  have u13 : ¬ P 426 := fun opp => c907 opp arg1 arg4
  have u14 : ¬ P 429 := fun opp => c900 opp arg1 arg3
  have u15 : ¬ P 430 := fun opp => c887 opp arg1 arg3
  have u16 : ¬ P 433 := fun opp => c881 opp arg1 arg3
  have u17 : ¬ P 434 := fun opp => c863 opp arg1 arg3
  have u18 : ¬ P 316 := fun opp => c1332 opp u0 u5
  have u19 : ¬ P 320 := fun opp => c1309 opp u0 u5
  have u20 : ¬ P 16 := fun opp => c35 opp u0
  have u21 : ¬ P 315 := fun opp => c1335 opp u20 u5
  have u22 : ¬ P 319 := fun opp => c1311 opp u20 u5
  have u23 : ¬ P 416 := fun opp => c954 opp arg4 arg3
  have u24 : ¬ P 420 := fun opp => c943 opp arg4 arg3
  have u25 : ¬ P 26 := fun opp => c51 opp arg4
  have u26 : ¬ P 415 := fun opp => c956 opp u25 arg3
  have u27 : ¬ P 419 := fun opp => c945 opp u25 arg3
  have u28 : ¬ P 19 := fun opp => c40 opp arg0
  have u29 : ¬ P 427 := fun opp => c906 opp u25 arg0
  have u30 : ¬ P 423 := fun opp => c927 opp u25 arg0
  have u31 : ¬ P 431 := fun opp => c886 opp arg4 arg0
  have u32 : ¬ P 424 := fun opp => c925 opp arg4 arg0
  have u33 : ¬ P 432 := fun opp => c883 opp arg3 arg0
  have u34 : ¬ P 428 := fun opp => c904 opp arg3 arg0
  have u35 : ¬ P 327 := fun opp => c1267 opp u20 u28
  have u36 : ¬ P 323 := fun opp => c1289 opp u20 u28
  have u37 : ¬ P 331 := fun opp => c1249 opp u0 u28
  have u38 : ¬ P 324 := fun opp => c1287 opp u0 u28
  have u39 : ¬ P 332 := fun opp => c1246 opp u5 u28
  have u40 : ¬ P 328 := fun opp => c1265 opp u5 u28
  have u41 : P 418 := Classical.byContradiction fun opp => c650 u26 u23 arg2 opp u27 u24 u10 u11 u30 u32 u12 u13 u29 u34 u14 u15 u31 u33 u16 u17
  have u42 : ¬ P 318 := fun opp => c729 u41 opp
  have u43 : ¬ P 317 := fun opp => c730 u41 opp
  exact c495 u21 u18 u43 u42 u22 u19 u1 u2 u36 u38 u3 u4 u35 u40 u6 u7 u37 u39 u8 u9

private theorem r2888 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c25 : C25 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c152 : C152 P)
    (c146 : C146 P)
    (c140 : C140 P)
    (c134 : C134 P)
    (c128 : C128 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c825 : C825 P)
    (c2218 : C2218 P)
    (c123 : C123 P)
    : C2888 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 17 := fun opp => c36 opp arg4
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 3 := fun opp => c6 opp u3
  have u5 : ¬ P 2 := fun opp => c5 opp u4
  have u6 : ¬ P 1 := fun opp => c3 opp u5
  have u7 : ¬ P 0 := fun opp => c1 opp u6
  have u8 : ¬ P 75 := fun opp => c2281 opp u7 u3
  have u9 : ¬ P 79 := fun opp => c2265 opp u7 u3
  have u10 : ¬ P 12 := fun opp => c25 opp u1
  have u11 : ¬ P 83 := fun opp => c2253 opp u7 u10
  have u12 : ¬ P 87 := fun opp => c2238 opp u7 u10
  have u13 : ¬ P 24 := fun opp => c47 opp arg4
  have u14 : ¬ P 22 := fun opp => c44 opp u13
  have u15 : ¬ P 93 := fun opp => c152 opp u7 u4 u3 u10 u14
  have u16 : ¬ P 89 := fun opp => c146 opp u7 u4 u3 u10 u14
  have u17 : ¬ P 85 := fun opp => c140 opp u7 u4 u3 u10 u14
  have u18 : ¬ P 81 := fun opp => c134 opp u7 u4 u3 u10 u14
  have u19 : ¬ P 77 := fun opp => c128 opp u7 u4 u3 u10 u14
  have u20 : ¬ P 84 := fun opp => c2251 opp u4 u10
  have u21 : ¬ P 91 := fun opp => c2217 opp u4 u10
  have u22 : ¬ P 76 := fun opp => c2279 opp u4 u3
  have u23 : ¬ P 80 := fun opp => c2263 opp u4 u3
  have u24 : ¬ P 88 := fun opp => c2235 opp u3 u10
  have u25 : ¬ P 92 := fun opp => c2214 opp u3 u10
  have u26 : ¬ P 94 := fun opp => c825 opp arg0
  have u27 : ¬ P 90 := fun opp => c2218 opp arg0 u0
  exact c123 u8 u22 u19 arg3 u9 u23 u18 arg2 u11 u20 u17 arg1 u12 u24 u16 u27 u21 u25 u15 u26

private theorem r2889 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c1603 : C1603 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1602 : C1602 P)
    (c785 : C785 P)
    (c28 : C28 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c15 : C15 P)
    (c46 : C46 P)
    (c183 : C183 P)
    (c177 : C177 P)
    (c171 : C171 P)
    (c165 : C165 P)
    (c159 : C159 P)
    (c162 : C162 P)
    (c156 : C156 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c822 : C822 P)
    (c2146 : C2146 P)
    (c154 : C154 P)
    : C2889 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 17 := fun opp => c36 opp arg2
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 98 := fun opp => c1603 arg1 opp u4
  have u6 : ¬ P 24 := fun opp => c47 opp arg2
  have u7 : ¬ P 22 := fun opp => c44 opp u6
  have u8 : ¬ P 21 := fun opp => c43 opp u7
  have u9 : ¬ P 20 := fun opp => c41 opp u8
  have u10 : ¬ P 106 := fun opp => c1602 arg1 opp u9
  have u11 : ¬ P 102 := fun opp => c785 arg1 opp
  have u12 : ¬ P 13 := fun opp => c28 opp u1
  have u13 : ¬ P 3 := fun opp => c6 opp u3
  have u14 : ¬ P 2 := fun opp => c5 opp u13
  have u15 : ¬ P 1 := fun opp => c3 opp u14
  have u16 : ¬ P 103 := fun opp => c2183 opp u15 u12
  have u17 : ¬ P 107 := fun opp => c2173 opp u15 u12
  have u18 : ¬ P 7 := fun opp => c15 opp u2
  have u19 : ¬ P 23 := fun opp => c46 opp u6
  have u20 : ¬ P 113 := fun opp => c183 opp u15 u14 u18 u12 u19
  have u21 : ¬ P 109 := fun opp => c177 opp u15 u14 u18 u12 u19
  have u22 : ¬ P 105 := fun opp => c171 opp u15 u14 u18 u12 u19
  have u23 : ¬ P 101 := fun opp => c165 opp u15 u14 u18 u12 u19
  have u24 : ¬ P 97 := fun opp => c159 opp u15 u14 u18 u12 u19
  have u25 : ¬ P 99 := fun opp => c162 opp u15 u14 u18 u12 u19
  have u26 : ¬ P 95 := fun opp => c156 opp u15 u14 u18 u12 u19
  have u27 : ¬ P 96 := fun opp => c2198 opp u14 u18
  have u28 : ¬ P 100 := fun opp => c2190 opp u14 u18
  have u29 : ¬ P 104 := fun opp => c2182 opp u14 u12
  have u30 : ¬ P 111 := fun opp => c2159 opp u14 u12
  have u31 : ¬ P 108 := fun opp => c2172 opp u18 u12
  have u32 : ¬ P 112 := fun opp => c2156 opp u18 u12
  have u33 : ¬ P 110 := fun opp => c822 opp arg0
  have u34 : ¬ P 114 := fun opp => c2146 opp arg0 u19
  exact c154 u26 u27 u24 u5 u25 u28 u23 u11 u16 u29 u22 u10 u17 u31 u21 u33 u30 u32 u20 u34

private theorem r2890 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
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
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c41 : C41 P)
    (c2172 : C2172 P)
    (c2156 : C2156 P)
    (c35 : C35 P)
    (c785 : C785 P)
    (c1602 : C1602 P)
    (c1603 : C1603 P)
    (c2889 : C2889 P)
    (c92 : C92 P)
    (c2145 : C2145 P)
    (c2161 : C2161 P)
    (c154 : C154 P)
    : C2890 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 17 := fun opp => c36 opp arg4
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 3 := fun opp => c6 opp u3
  have u6 : ¬ P 2 := fun opp => c5 opp u5
  have u7 : ¬ P 1 := fun opp => c3 opp u6
  have u8 : ¬ P 0 := fun opp => c1 opp u7
  have u9 : ¬ P 55 := fun opp => c2349 opp u8 u4
  have u10 : ¬ P 59 := fun opp => c2333 opp u8 u4
  have u11 : ¬ P 12 := fun opp => c25 opp u1
  have u12 : ¬ P 11 := fun opp => c23 opp u11
  have u13 : ¬ P 63 := fun opp => c2323 opp u8 u12
  have u14 : ¬ P 67 := fun opp => c2310 opp u8 u12
  have u15 : ¬ P 24 := fun opp => c47 opp arg4
  have u16 : ¬ P 22 := fun opp => c44 opp u15
  have u17 : ¬ P 21 := fun opp => c43 opp u16
  have u18 : ¬ P 73 := fun opp => c121 opp u8 u6 u4 u12 u17
  have u19 : ¬ P 69 := fun opp => c115 opp u8 u6 u4 u12 u17
  have u20 : ¬ P 65 := fun opp => c109 opp u8 u6 u4 u12 u17
  have u21 : ¬ P 61 := fun opp => c103 opp u8 u6 u4 u12 u17
  have u22 : ¬ P 57 := fun opp => c97 opp u8 u6 u4 u12 u17
  have u23 : ¬ P 13 := fun opp => c28 opp u1
  have u24 : ¬ P 103 := fun opp => c2183 opp u7 u23
  have u25 : ¬ P 107 := fun opp => c2173 opp u7 u23
  have u26 : ¬ P 7 := fun opp => c15 opp u2
  have u27 : ¬ P 23 := fun opp => c46 opp u15
  have u28 : ¬ P 113 := fun opp => c183 opp u7 u6 u26 u23 u27
  have u29 : ¬ P 109 := fun opp => c177 opp u7 u6 u26 u23 u27
  have u30 : ¬ P 105 := fun opp => c171 opp u7 u6 u26 u23 u27
  have u31 : ¬ P 101 := fun opp => c165 opp u7 u6 u26 u23 u27
  have u32 : ¬ P 97 := fun opp => c159 opp u7 u6 u26 u23 u27
  have u33 : ¬ P 64 := fun opp => c2321 opp u6 u12
  have u34 : ¬ P 71 := fun opp => c2294 opp u6 u12
  have u35 : ¬ P 99 := fun opp => c162 opp u7 u6 u26 u23 u27
  have u36 : ¬ P 95 := fun opp => c156 opp u7 u6 u26 u23 u27
  have u37 : ¬ P 96 := fun opp => c2198 opp u6 u26
  have u38 : ¬ P 100 := fun opp => c2190 opp u6 u26
  have u39 : ¬ P 104 := fun opp => c2182 opp u6 u23
  have u40 : ¬ P 111 := fun opp => c2159 opp u6 u23
  have u41 : ¬ P 56 := fun opp => c2347 opp u6 u4
  have u42 : ¬ P 60 := fun opp => c2331 opp u6 u4
  have u43 : ¬ P 68 := fun opp => c2308 opp u4 u12
  have u44 : ¬ P 72 := fun opp => c2292 opp u4 u12
  have u45 : ¬ P 20 := fun opp => c41 opp u17
  have u46 : ¬ P 108 := fun opp => c2172 opp u26 u23
  have u47 : ¬ P 112 := fun opp => c2156 opp u26 u23
  have u48 : ¬ P 16 := fun opp => c35 opp u0
  have u49 : ¬ P 102 := fun opp => c785 arg0 opp
  have u50 : ¬ P 106 := fun opp => c1602 arg0 opp u45
  have u51 : ¬ P 98 := fun opp => c1603 arg0 opp u4
  have u52 : ¬ P 70 := fun opp => c2889 opp arg0 arg4
  have u53 : P 74 := Classical.byContradiction fun opp => c92 u9 u41 u22 arg3 u10 u42 u21 arg2 u13 u33 u20 arg1 u14 u43 u19 u52 u34 u44 u18 opp
  have u54 : ¬ P 114 := fun opp => c2145 opp u53 u48
  have u55 : ¬ P 110 := fun opp => c2161 opp u53 u48
  exact c154 u36 u37 u32 u51 u35 u38 u31 u49 u24 u39 u30 u50 u25 u46 u29 u55 u40 u47 u28 u54

private theorem r2891 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c35 : C35 P)
    (c834 : C834 P)
    (c2282 : C2282 P)
    (c2888 : C2888 P)
    (c61 : C61 P)
    (c2791 : C2791 P)
    : C2891 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 17 := fun opp => c36 opp arg5
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 4 := fun opp => c8 opp u4
  have u6 : ¬ P 3 := fun opp => c6 opp u3
  have u7 : ¬ P 2 := fun opp => c5 opp u6
  have u8 : ¬ P 1 := fun opp => c3 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 35 := fun opp => c2393 opp u9 u5
  have u11 : ¬ P 39 := fun opp => c2385 opp u9 u5
  have u12 : ¬ P 12 := fun opp => c25 opp u1
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 43 := fun opp => c2377 opp u9 u14
  have u16 : ¬ P 47 := fun opp => c2367 opp u9 u14
  have u17 : ¬ P 24 := fun opp => c47 opp arg5
  have u18 : ¬ P 22 := fun opp => c44 opp u17
  have u19 : ¬ P 21 := fun opp => c43 opp u18
  have u20 : ¬ P 20 := fun opp => c41 opp u19
  have u21 : ¬ P 53 := fun opp => c90 opp u9 u8 u5 u14 u20
  have u22 : ¬ P 49 := fun opp => c84 opp u9 u8 u5 u14 u20
  have u23 : ¬ P 45 := fun opp => c78 opp u9 u8 u5 u14 u20
  have u24 : ¬ P 41 := fun opp => c72 opp u9 u8 u5 u14 u20
  have u25 : ¬ P 37 := fun opp => c66 opp u9 u8 u5 u14 u20
  have u26 : ¬ P 44 := fun opp => c2375 opp u8 u14
  have u27 : ¬ P 51 := fun opp => c2357 opp u8 u14
  have u28 : ¬ P 36 := fun opp => c2391 opp u8 u5
  have u29 : ¬ P 40 := fun opp => c2383 opp u8 u5
  have u30 : ¬ P 48 := fun opp => c2365 opp u5 u14
  have u31 : ¬ P 52 := fun opp => c2355 opp u5 u14
  have u32 : ¬ P 16 := fun opp => c35 opp u0
  have u33 : ¬ P 54 := fun opp => c834 arg0 opp
  have u34 : ¬ P 50 := fun opp => c2282 arg0 opp u32
  have u35 : P 86 := Classical.byContradiction fun opp => c2888 arg0 opp arg1 arg3 arg5
  have u36 : P 42 := Classical.byContradiction fun opp => c61 u10 u28 u25 arg4 u11 u29 u24 opp u15 u26 u23 arg2 u16 u30 u22 u34 u27 u31 u21 u33
  exact c2791 u35 u36 u6 u2

private theorem r2892 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c15 : C15 P)
    (c35 : C35 P)
    (c2295 : C2295 P)
    (c2296 : C2296 P)
    (c2804 : C2804 P)
    (c61 : C61 P)
    : C2892 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 17 := fun opp => c36 opp arg3
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 4 := fun opp => c8 opp u4
  have u6 : ¬ P 3 := fun opp => c6 opp u3
  have u7 : ¬ P 2 := fun opp => c5 opp u6
  have u8 : ¬ P 1 := fun opp => c3 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 35 := fun opp => c2393 opp u9 u5
  have u11 : ¬ P 39 := fun opp => c2385 opp u9 u5
  have u12 : ¬ P 12 := fun opp => c25 opp u1
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 43 := fun opp => c2377 opp u9 u14
  have u16 : ¬ P 47 := fun opp => c2367 opp u9 u14
  have u17 : ¬ P 24 := fun opp => c47 opp arg3
  have u18 : ¬ P 22 := fun opp => c44 opp u17
  have u19 : ¬ P 21 := fun opp => c43 opp u18
  have u20 : ¬ P 20 := fun opp => c41 opp u19
  have u21 : ¬ P 53 := fun opp => c90 opp u9 u8 u5 u14 u20
  have u22 : ¬ P 49 := fun opp => c84 opp u9 u8 u5 u14 u20
  have u23 : ¬ P 45 := fun opp => c78 opp u9 u8 u5 u14 u20
  have u24 : ¬ P 41 := fun opp => c72 opp u9 u8 u5 u14 u20
  have u25 : ¬ P 37 := fun opp => c66 opp u9 u8 u5 u14 u20
  have u26 : ¬ P 44 := fun opp => c2375 opp u8 u14
  have u27 : ¬ P 51 := fun opp => c2357 opp u8 u14
  have u28 : ¬ P 36 := fun opp => c2391 opp u8 u5
  have u29 : ¬ P 40 := fun opp => c2383 opp u8 u5
  have u30 : ¬ P 48 := fun opp => c2365 opp u5 u14
  have u31 : ¬ P 52 := fun opp => c2355 opp u5 u14
  have u32 : ¬ P 7 := fun opp => c15 opp u2
  have u33 : ¬ P 16 := fun opp => c35 opp u0
  have u34 : ¬ P 54 := fun opp => c2295 arg0 opp u33
  have u35 : ¬ P 50 := fun opp => c2296 arg0 opp u33
  have u36 : ¬ P 42 := fun opp => c2804 arg0 opp u4 u32
  exact c61 u10 u28 u25 arg2 u11 u29 u24 u36 u15 u26 u23 arg1 u16 u30 u22 u35 u27 u31 u21 u34

private theorem r2894 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c35 : C35 P)
    (c15 : C15 P)
    (c51 : C51 P)
    (c252 : C252 P)
    (c1987 : C1987 P)
    (c1971 : C1971 P)
    (c1960 : C1960 P)
    (c1946 : C1946 P)
    (c276 : C276 P)
    (c270 : C270 P)
    (c264 : C264 P)
    (c258 : C258 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c1958 : C1958 P)
    (c1928 : C1928 P)
    (c1943 : C1943 P)
    (c1925 : C1925 P)
    (c1985 : C1985 P)
    (c1969 : C1969 P)
    (c811 : C811 P)
    (c1913 : C1913 P)
    (c1948 : C1948 P)
    (c1962 : C1962 P)
    (c2809 : C2809 P)
    (c247 : C247 P)
    (c2744 : C2744 P)
    (c2874 : C2874 P)
    (c61 : C61 P)
    : C2894 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 17 := fun opp => c36 opp arg3
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 4 := fun opp => c8 opp u4
  have u6 : ¬ P 3 := fun opp => c6 opp u3
  have u7 : ¬ P 2 := fun opp => c5 opp u6
  have u8 : ¬ P 1 := fun opp => c3 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 35 := fun opp => c2393 opp u9 u5
  have u11 : ¬ P 39 := fun opp => c2385 opp u9 u5
  have u12 : ¬ P 12 := fun opp => c25 opp u1
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 43 := fun opp => c2377 opp u9 u14
  have u16 : ¬ P 47 := fun opp => c2367 opp u9 u14
  have u17 : ¬ P 24 := fun opp => c47 opp arg3
  have u18 : ¬ P 22 := fun opp => c44 opp u17
  have u19 : ¬ P 21 := fun opp => c43 opp u18
  have u20 : ¬ P 20 := fun opp => c41 opp u19
  have u21 : ¬ P 53 := fun opp => c90 opp u9 u8 u5 u14 u20
  have u22 : ¬ P 49 := fun opp => c84 opp u9 u8 u5 u14 u20
  have u23 : ¬ P 45 := fun opp => c78 opp u9 u8 u5 u14 u20
  have u24 : ¬ P 41 := fun opp => c72 opp u9 u8 u5 u14 u20
  have u25 : ¬ P 37 := fun opp => c66 opp u9 u8 u5 u14 u20
  have u26 : ¬ P 44 := fun opp => c2375 opp u8 u14
  have u27 : ¬ P 51 := fun opp => c2357 opp u8 u14
  have u28 : ¬ P 16 := fun opp => c35 opp u0
  have u29 : ¬ P 7 := fun opp => c15 opp u2
  have u30 : ¬ P 26 := fun opp => c51 opp arg3
  have u31 : ¬ P 157 := fun opp => c252 opp u5 u4 u29 u28 u30
  have u32 : ¬ P 155 := fun opp => c1987 opp u5 u29
  have u33 : ¬ P 159 := fun opp => c1971 opp u5 u29
  have u34 : ¬ P 163 := fun opp => c1960 opp u5 u28
  have u35 : ¬ P 167 := fun opp => c1946 opp u5 u28
  have u36 : ¬ P 173 := fun opp => c276 opp u5 u4 u29 u28 u30
  have u37 : ¬ P 169 := fun opp => c270 opp u5 u4 u29 u28 u30
  have u38 : ¬ P 165 := fun opp => c264 opp u5 u4 u29 u28 u30
  have u39 : ¬ P 161 := fun opp => c258 opp u5 u4 u29 u28 u30
  have u40 : ¬ P 36 := fun opp => c2391 opp u8 u5
  have u41 : ¬ P 40 := fun opp => c2383 opp u8 u5
  have u42 : ¬ P 48 := fun opp => c2365 opp u5 u14
  have u43 : ¬ P 52 := fun opp => c2355 opp u5 u14
  have u44 : ¬ P 164 := fun opp => c1958 opp u4 u28
  have u45 : ¬ P 171 := fun opp => c1928 opp u4 u28
  have u46 : ¬ P 168 := fun opp => c1943 opp u29 u28
  have u47 : ¬ P 172 := fun opp => c1925 opp u29 u28
  have u48 : ¬ P 156 := fun opp => c1985 opp u4 u29
  have u49 : ¬ P 160 := fun opp => c1969 opp u4 u29
  have u50 : ¬ P 170 := fun opp => c811 opp arg0
  have u51 : ¬ P 174 := fun opp => c1913 opp arg0 u30
  have u52 : ¬ P 166 := fun opp => c1948 opp arg0 u28
  have u53 : ¬ P 162 := fun opp => c1962 opp arg0 u29
  have u54 : ¬ P 42 := fun opp => c2809 arg0 opp u7 u29
  have u55 : P 158 := Classical.byContradiction fun opp => c247 u32 u48 u31 opp u33 u49 u39 u53 u34 u44 u38 u52 u35 u46 u37 u50 u45 u47 u36 u51
  have u56 : ¬ P 50 := fun opp => c2744 u55 arg0 opp u7
  have u57 : ¬ P 54 := fun opp => c2874 u55 arg0 opp u7 u20
  exact c61 u10 u40 u25 arg2 u11 u41 u24 u54 u15 u26 u23 arg1 u16 u42 u22 u56 u27 u43 u21 u57

private theorem r2895 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c28 : C28 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c57 : C57 P)
    (c35 : C35 P)
    (c400 : C400 P)
    (c394 : C394 P)
    (c388 : C388 P)
    (c382 : C382 P)
    (c376 : C376 P)
    (c1620 : C1620 P)
    (c1600 : C1600 P)
    (c1618 : C1618 P)
    (c1584 : C1584 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1598 : C1598 P)
    (c1582 : C1582 P)
    (c783 : C783 P)
    (c1568 : C1568 P)
    (c1604 : C1604 P)
    (c1625 : C1625 P)
    (c371 : C371 P)
    : C2895 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 27 := fun opp => c52 opp arg2
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 13 := fun opp => c28 opp u2
  have u4 : ¬ P 12 := fun opp => c25 opp u2
  have u5 : ¬ P 11 := fun opp => c23 opp u4
  have u6 : ¬ P 10 := fun opp => c20 opp u5
  have u7 : ¬ P 235 := fun opp => c1669 opp u6 u3
  have u8 : ¬ P 239 := fun opp => c1643 opp u6 u3
  have u9 : ¬ P 30 := fun opp => c57 opp arg2
  have u10 : ¬ P 16 := fun opp => c35 opp u1
  have u11 : ¬ P 253 := fun opp => c400 opp u6 u5 u3 u10 u9
  have u12 : ¬ P 249 := fun opp => c394 opp u6 u5 u3 u10 u9
  have u13 : ¬ P 245 := fun opp => c388 opp u6 u5 u3 u10 u9
  have u14 : ¬ P 241 := fun opp => c382 opp u6 u5 u3 u10 u9
  have u15 : ¬ P 237 := fun opp => c376 opp u6 u5 u3 u10 u9
  have u16 : ¬ P 243 := fun opp => c1620 opp u6 u10
  have u17 : ¬ P 247 := fun opp => c1600 opp u6 u10
  have u18 : ¬ P 244 := fun opp => c1618 opp u5 u10
  have u19 : ¬ P 251 := fun opp => c1584 opp u5 u10
  have u20 : ¬ P 236 := fun opp => c1667 opp u5 u3
  have u21 : ¬ P 240 := fun opp => c1641 opp u5 u3
  have u22 : ¬ P 248 := fun opp => c1598 opp u3 u10
  have u23 : ¬ P 252 := fun opp => c1582 opp u3 u10
  have u24 : ¬ P 250 := fun opp => c783 opp arg0
  have u25 : ¬ P 254 := fun opp => c1568 opp arg0 u9
  have u26 : ¬ P 246 := fun opp => c1604 opp arg0 u10
  have u27 : ¬ P 242 := fun opp => c1625 opp arg0 u3
  exact c371 u7 u20 u15 arg1 u8 u21 u14 u27 u16 u18 u13 u26 u17 u22 u12 u24 u19 u23 u11 u25

private theorem r2896 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c35 : C35 P)
    (c2892 : C2892 P)
    (c2894 : C2894 P)
    (c92 : C92 P)
    (c834 : C834 P)
    (c2282 : C2282 P)
    (c2891 : C2891 P)
    (c61 : C61 P)
    (c2255 : C2255 P)
    : C2896 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 17 := fun opp => c36 opp arg5
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 4 := fun opp => c8 opp u4
  have u6 : ¬ P 3 := fun opp => c6 opp u3
  have u7 : ¬ P 2 := fun opp => c5 opp u6
  have u8 : ¬ P 1 := fun opp => c3 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 35 := fun opp => c2393 opp u9 u5
  have u11 : ¬ P 39 := fun opp => c2385 opp u9 u5
  have u12 : ¬ P 12 := fun opp => c25 opp u1
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 43 := fun opp => c2377 opp u9 u14
  have u16 : ¬ P 47 := fun opp => c2367 opp u9 u14
  have u17 : ¬ P 55 := fun opp => c2349 opp u9 u4
  have u18 : ¬ P 59 := fun opp => c2333 opp u9 u4
  have u19 : ¬ P 24 := fun opp => c47 opp arg5
  have u20 : ¬ P 22 := fun opp => c44 opp u19
  have u21 : ¬ P 21 := fun opp => c43 opp u20
  have u22 : ¬ P 20 := fun opp => c41 opp u21
  have u23 : ¬ P 53 := fun opp => c90 opp u9 u8 u5 u14 u22
  have u24 : ¬ P 49 := fun opp => c84 opp u9 u8 u5 u14 u22
  have u25 : ¬ P 45 := fun opp => c78 opp u9 u8 u5 u14 u22
  have u26 : ¬ P 41 := fun opp => c72 opp u9 u8 u5 u14 u22
  have u27 : ¬ P 37 := fun opp => c66 opp u9 u8 u5 u14 u22
  have u28 : ¬ P 63 := fun opp => c2323 opp u9 u13
  have u29 : ¬ P 67 := fun opp => c2310 opp u9 u13
  have u30 : ¬ P 73 := fun opp => c121 opp u9 u7 u4 u13 u21
  have u31 : ¬ P 69 := fun opp => c115 opp u9 u7 u4 u13 u21
  have u32 : ¬ P 65 := fun opp => c109 opp u9 u7 u4 u13 u21
  have u33 : ¬ P 61 := fun opp => c103 opp u9 u7 u4 u13 u21
  have u34 : ¬ P 57 := fun opp => c97 opp u9 u7 u4 u13 u21
  have u35 : ¬ P 44 := fun opp => c2375 opp u8 u14
  have u36 : ¬ P 51 := fun opp => c2357 opp u8 u14
  have u37 : ¬ P 36 := fun opp => c2391 opp u8 u5
  have u38 : ¬ P 40 := fun opp => c2383 opp u8 u5
  have u39 : ¬ P 64 := fun opp => c2321 opp u7 u13
  have u40 : ¬ P 71 := fun opp => c2294 opp u7 u13
  have u41 : ¬ P 48 := fun opp => c2365 opp u5 u14
  have u42 : ¬ P 52 := fun opp => c2355 opp u5 u14
  have u43 : ¬ P 56 := fun opp => c2347 opp u7 u4
  have u44 : ¬ P 60 := fun opp => c2331 opp u7 u4
  have u45 : ¬ P 68 := fun opp => c2308 opp u4 u13
  have u46 : ¬ P 72 := fun opp => c2292 opp u4 u13
  have u47 : ¬ P 16 := fun opp => c35 opp u0
  have u48 : ¬ P 70 := fun opp => c2892 opp arg0 arg4 arg5
  have u49 : ¬ P 66 := fun opp => c2894 opp arg0 arg4 arg5
  have u50 : P 74 := Classical.byContradiction fun opp => c92 u17 u43 u34 arg2 u18 u44 u33 arg1 u28 u39 u32 u49 u29 u45 u31 u48 u40 u46 u30 opp
  have u51 : ¬ P 54 := fun opp => c834 u50 opp
  have u52 : ¬ P 50 := fun opp => c2282 u50 opp u47
  have u53 : P 82 := Classical.byContradiction fun opp => c2891 u50 opp arg0 arg3 arg4 arg5
  have u54 : P 42 := Classical.byContradiction fun opp => c61 u10 u37 u27 arg4 u11 u38 u26 opp u15 u35 u25 arg0 u16 u41 u24 u52 u36 u42 u23 u51
  exact c2255 u53 u54 u2

private theorem r2897 (P : Nat → Prop)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c43 : C43 P)
    (c1736 : C1736 P)
    (c1754 : C1754 P)
    (c2596 : C2596 P)
    (c2598 : C2598 P)
    (c2704 : C2704 P)
    (c2707 : C2707 P)
    (c2853 : C2853 P)
    (c309 : C309 P)
    (c433 : C433 P)
    (c1460 : C1460 P)
    : C2897 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg32 arg33 arg34
  have u0 : ¬ P 14 := fun opp => c30 opp arg34
  have u1 : ¬ P 8 := fun opp => c16 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : ¬ P 21 := fun opp => c43 opp arg33
  have u5 : ¬ P 214 := fun opp => c1736 opp arg0 arg2
  have u6 : ¬ P 210 := fun opp => c1754 opp arg0 arg2
  have u7 : ¬ P 294 := fun opp => c2596 opp arg0 arg2 arg33
  have u8 : ¬ P 290 := fun opp => c2598 opp arg0 arg2 u4
  have u9 : ¬ P 206 := fun opp => c2704 opp arg0 arg2 arg34
  have u10 : ¬ P 202 := fun opp => c2707 opp arg0 arg2 u1
  have u11 : ¬ P 286 := fun opp => c2853 opp arg0 arg2 arg34 u4
  have u12 : P 198 := Classical.byContradiction fun opp => c309 arg5 arg3 arg11 opp arg6 arg4 arg10 u10 arg27 arg25 arg9 u9 arg28 arg12 arg8 u6 arg26 arg13 arg7 u5
  have u13 : P 282 := Classical.byContradiction fun opp => c433 arg31 arg29 arg18 arg1 arg32 arg30 arg17 opp arg23 arg21 arg16 u11 arg24 arg19 arg15 u8 arg22 arg20 arg14 u7
  exact c1460 u13 u12 u3

private theorem r2898 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c152 : C152 P)
    (c146 : C146 P)
    (c140 : C140 P)
    (c134 : C134 P)
    (c128 : C128 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c15 : C15 P)
    (c2254 : C2254 P)
    (c2324 : C2324 P)
    (c2784 : C2784 P)
    (c2790 : C2790 P)
    (c2895 : C2895 P)
    (c123 : C123 P)
    (c2677 : C2677 P)
    (c827 : C827 P)
    (c61 : C61 P)
    : C2898 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 27 := fun opp => c52 opp arg5
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 8 := fun opp => c16 opp u2
  have u4 : ¬ P 6 := fun opp => c13 opp u3
  have u5 : ¬ P 5 := fun opp => c11 opp u4
  have u6 : ¬ P 4 := fun opp => c8 opp u5
  have u7 : ¬ P 3 := fun opp => c6 opp u4
  have u8 : ¬ P 2 := fun opp => c5 opp u7
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 35 := fun opp => c2393 opp u10 u6
  have u12 : ¬ P 39 := fun opp => c2385 opp u10 u6
  have u13 : ¬ P 12 := fun opp => c25 opp u2
  have u14 : ¬ P 11 := fun opp => c23 opp u13
  have u15 : ¬ P 10 := fun opp => c20 opp u14
  have u16 : ¬ P 43 := fun opp => c2377 opp u10 u15
  have u17 : ¬ P 47 := fun opp => c2367 opp u10 u15
  have u18 : ¬ P 24 := fun opp => c47 opp u0
  have u19 : ¬ P 22 := fun opp => c44 opp u18
  have u20 : ¬ P 21 := fun opp => c43 opp u19
  have u21 : ¬ P 20 := fun opp => c41 opp u20
  have u22 : ¬ P 53 := fun opp => c90 opp u10 u9 u6 u15 u21
  have u23 : ¬ P 49 := fun opp => c84 opp u10 u9 u6 u15 u21
  have u24 : ¬ P 45 := fun opp => c78 opp u10 u9 u6 u15 u21
  have u25 : ¬ P 41 := fun opp => c72 opp u10 u9 u6 u15 u21
  have u26 : ¬ P 37 := fun opp => c66 opp u10 u9 u6 u15 u21
  have u27 : ¬ P 75 := fun opp => c2281 opp u10 u4
  have u28 : ¬ P 79 := fun opp => c2265 opp u10 u4
  have u29 : ¬ P 83 := fun opp => c2253 opp u10 u13
  have u30 : ¬ P 87 := fun opp => c2238 opp u10 u13
  have u31 : ¬ P 93 := fun opp => c152 opp u10 u7 u4 u13 u19
  have u32 : ¬ P 89 := fun opp => c146 opp u10 u7 u4 u13 u19
  have u33 : ¬ P 85 := fun opp => c140 opp u10 u7 u4 u13 u19
  have u34 : ¬ P 81 := fun opp => c134 opp u10 u7 u4 u13 u19
  have u35 : ¬ P 77 := fun opp => c128 opp u10 u7 u4 u13 u19
  have u36 : ¬ P 44 := fun opp => c2375 opp u9 u15
  have u37 : ¬ P 51 := fun opp => c2357 opp u9 u15
  have u38 : ¬ P 36 := fun opp => c2391 opp u9 u6
  have u39 : ¬ P 40 := fun opp => c2383 opp u9 u6
  have u40 : ¬ P 48 := fun opp => c2365 opp u6 u15
  have u41 : ¬ P 52 := fun opp => c2355 opp u6 u15
  have u42 : ¬ P 84 := fun opp => c2251 opp u7 u13
  have u43 : ¬ P 91 := fun opp => c2217 opp u7 u13
  have u44 : ¬ P 76 := fun opp => c2279 opp u7 u4
  have u45 : ¬ P 80 := fun opp => c2263 opp u7 u4
  have u46 : ¬ P 88 := fun opp => c2235 opp u4 u13
  have u47 : ¬ P 92 := fun opp => c2214 opp u4 u13
  have u48 : ¬ P 7 := fun opp => c15 opp u3
  have u49 : ¬ P 82 := fun opp => c2254 opp arg0 arg4
  have u50 : ¬ P 42 := fun opp => c2324 arg0 opp u48
  have u51 : ¬ P 90 := fun opp => c2784 opp arg0 u4 arg4
  have u52 : ¬ P 86 := fun opp => c2790 opp arg0 u7 arg4
  have u53 : P 238 := Classical.byContradiction fun opp => c2895 arg0 opp arg5
  have u54 : P 94 := Classical.byContradiction fun opp => c123 u27 u44 u35 arg2 u28 u45 u34 u49 u29 u42 u33 u52 u30 u46 u32 u51 u43 u47 u31 opp
  have u55 : ¬ P 50 := fun opp => c2677 u53 arg0 opp u8
  have u56 : ¬ P 54 := fun opp => c827 u54 opp
  exact c61 u11 u38 u26 arg3 u12 u39 u25 u50 u16 u36 u24 arg1 u17 u40 u23 u55 u37 u41 u22 u56

private theorem r2899 (P : Nat → Prop)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c28 : C28 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c35 : C35 P)
    (c400 : C400 P)
    (c394 : C394 P)
    (c388 : C388 P)
    (c382 : C382 P)
    (c376 : C376 P)
    (c1620 : C1620 P)
    (c1600 : C1600 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c1618 : C1618 P)
    (c1584 : C1584 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c15 : C15 P)
    (c1598 : C1598 P)
    (c1582 : C1582 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c1588 : C1588 P)
    (c2602 : C2602 P)
    (c2608 : C2608 P)
    (c2635 : C2635 P)
    (c2653 : C2653 P)
    (c2666 : C2666 P)
    (c2857 : C2857 P)
    (c2859 : C2859 P)
    (c402 : C402 P)
    (c371 : C371 P)
    (c1545 : C1545 P)
    : C2899 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : ¬ P 14 := fun opp => c30 opp arg8
  have u1 : ¬ P 8 := fun opp => c16 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : ¬ P 2 := fun opp => c5 opp u3
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 0 := fun opp => c1 opp u5
  have u7 : ¬ P 13 := fun opp => c28 opp u0
  have u8 : ¬ P 12 := fun opp => c25 opp u0
  have u9 : ¬ P 11 := fun opp => c23 opp u8
  have u10 : ¬ P 10 := fun opp => c20 opp u9
  have u11 : ¬ P 235 := fun opp => c1669 opp u10 u7
  have u12 : ¬ P 239 := fun opp => c1643 opp u10 u7
  have u13 : ¬ P 16 := fun opp => c35 opp arg8
  have u14 : ¬ P 253 := fun opp => c400 opp u10 u9 u7 u13 arg9
  have u15 : ¬ P 249 := fun opp => c394 opp u10 u9 u7 u13 arg9
  have u16 : ¬ P 245 := fun opp => c388 opp u10 u9 u7 u13 arg9
  have u17 : ¬ P 241 := fun opp => c382 opp u10 u9 u7 u13 arg9
  have u18 : ¬ P 237 := fun opp => c376 opp u10 u9 u7 u13 arg9
  have u19 : ¬ P 243 := fun opp => c1620 opp u10 u13
  have u20 : ¬ P 247 := fun opp => c1600 opp u10 u13
  have u21 : ¬ P 255 := fun opp => c1566 opp u10 u0
  have u22 : ¬ P 259 := fun opp => c1543 opp u10 u0
  have u23 : ¬ P 263 := fun opp => c1532 opp u10 arg8
  have u24 : ¬ P 267 := fun opp => c1520 opp u10 arg8
  have u25 : ¬ P 244 := fun opp => c1618 opp u9 u13
  have u26 : ¬ P 251 := fun opp => c1584 opp u9 u13
  have u27 : ¬ P 236 := fun opp => c1667 opp u9 u7
  have u28 : ¬ P 240 := fun opp => c1641 opp u9 u7
  have u29 : ¬ P 264 := fun opp => c1530 opp u8 arg8
  have u30 : ¬ P 271 := fun opp => c1506 opp u8 arg8
  have u31 : ¬ P 7 := fun opp => c15 opp u1
  have u32 : ¬ P 248 := fun opp => c1598 opp u7 u13
  have u33 : ¬ P 252 := fun opp => c1582 opp u7 u13
  have u34 : ¬ P 256 := fun opp => c1564 opp u8 u0
  have u35 : ¬ P 260 := fun opp => c1541 opp u8 u0
  have u36 : ¬ P 268 := fun opp => c1518 opp u0 arg8
  have u37 : ¬ P 272 := fun opp => c1504 opp u0 arg8
  have u38 : ¬ P 250 := fun opp => c1588 opp arg0 u31
  have u39 : ¬ P 274 := fun opp => c2602 opp arg0 u6 u31
  have u40 : ¬ P 270 := fun opp => c2608 opp arg0 arg1 u31
  have u41 : ¬ P 254 := fun opp => c2635 opp arg0 u31 arg9
  have u42 : ¬ P 246 := fun opp => c2653 opp arg0 u31 u13
  have u43 : ¬ P 242 := fun opp => c2666 opp arg0 u31 u7
  have u44 : ¬ P 266 := fun opp => c2857 opp arg0 arg1 u31 arg8
  have u45 : ¬ P 262 := fun opp => c2859 opp arg0 arg1 u31 u0
  have u46 : P 258 := Classical.byContradiction fun opp => c402 u21 u34 arg6 opp u22 u35 arg5 u45 u23 u29 arg4 u44 u24 u36 arg3 u40 u30 u37 arg2 u39
  have u47 : P 238 := Classical.byContradiction fun opp => c371 u11 u27 u18 opp u12 u28 u17 u43 u19 u25 u16 u42 u20 u32 u15 u38 u26 u33 u14 u41
  exact c1545 u46 u47 arg7

private theorem r2900 (P : Nat → Prop)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c1736 : C1736 P)
    (c1754 : C1754 P)
    (c2704 : C2704 P)
    (c2707 : C2707 P)
    (c2897 : C2897 P)
    (c309 : C309 P)
    (c1472 : C1472 P)
    : C2900 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg32 arg33
  have u0 : ¬ P 14 := fun opp => c30 opp arg33
  have u1 : ¬ P 8 := fun opp => c16 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : ¬ P 214 := fun opp => c1736 opp arg0 arg1
  have u5 : ¬ P 210 := fun opp => c1754 opp arg0 arg1
  have u6 : ¬ P 206 := fun opp => c2704 opp arg0 arg1 arg33
  have u7 : ¬ P 202 := fun opp => c2707 opp arg0 arg1 u1
  have u8 : P 278 := Classical.byContradiction fun opp => c2897 arg0 opp arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg32 arg33
  have u9 : P 198 := Classical.byContradiction fun opp => c309 arg4 arg2 arg10 opp arg5 arg3 arg9 u7 arg26 arg24 arg8 u6 arg27 arg11 arg7 u5 arg25 arg12 arg6 u4
  exact c1472 u8 u9 u3

private theorem r2901 (P : Nat → Prop)
    (c52 : C52 P)
    (c2898 : C2898 P)
    (c2896 : C2896 P)
    : C2901 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 27 := fun opp => c52 opp arg5
  have u1 : ¬ P 62 := fun opp => c2898 opp arg2 arg0 arg1 arg4 arg5
  exact c2896 arg2 u1 arg3 arg0 arg1 u0

private theorem r2902 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c90 : C90 P)
    (c84 : C84 P)
    (c78 : C78 P)
    (c72 : C72 P)
    (c66 : C66 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c35 : C35 P)
    (c2892 : C2892 P)
    (c2894 : C2894 P)
    (c2901 : C2901 P)
    (c2797 : C2797 P)
    (c2798 : C2798 P)
    (c92 : C92 P)
    (c834 : C834 P)
    (c2282 : C2282 P)
    (c61 : C61 P)
    : C2902 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 27 := fun opp => c52 opp arg4
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 8 := fun opp => c16 opp u2
  have u4 : ¬ P 6 := fun opp => c13 opp u3
  have u5 : ¬ P 5 := fun opp => c11 opp u4
  have u6 : ¬ P 4 := fun opp => c8 opp u5
  have u7 : ¬ P 3 := fun opp => c6 opp u4
  have u8 : ¬ P 2 := fun opp => c5 opp u7
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 35 := fun opp => c2393 opp u10 u6
  have u12 : ¬ P 39 := fun opp => c2385 opp u10 u6
  have u13 : ¬ P 12 := fun opp => c25 opp u2
  have u14 : ¬ P 11 := fun opp => c23 opp u13
  have u15 : ¬ P 10 := fun opp => c20 opp u14
  have u16 : ¬ P 43 := fun opp => c2377 opp u10 u15
  have u17 : ¬ P 47 := fun opp => c2367 opp u10 u15
  have u18 : ¬ P 55 := fun opp => c2349 opp u10 u5
  have u19 : ¬ P 59 := fun opp => c2333 opp u10 u5
  have u20 : ¬ P 24 := fun opp => c47 opp u0
  have u21 : ¬ P 22 := fun opp => c44 opp u20
  have u22 : ¬ P 21 := fun opp => c43 opp u21
  have u23 : ¬ P 20 := fun opp => c41 opp u22
  have u24 : ¬ P 53 := fun opp => c90 opp u10 u9 u6 u15 u23
  have u25 : ¬ P 49 := fun opp => c84 opp u10 u9 u6 u15 u23
  have u26 : ¬ P 45 := fun opp => c78 opp u10 u9 u6 u15 u23
  have u27 : ¬ P 41 := fun opp => c72 opp u10 u9 u6 u15 u23
  have u28 : ¬ P 37 := fun opp => c66 opp u10 u9 u6 u15 u23
  have u29 : ¬ P 63 := fun opp => c2323 opp u10 u14
  have u30 : ¬ P 67 := fun opp => c2310 opp u10 u14
  have u31 : ¬ P 73 := fun opp => c121 opp u10 u8 u5 u14 u22
  have u32 : ¬ P 69 := fun opp => c115 opp u10 u8 u5 u14 u22
  have u33 : ¬ P 65 := fun opp => c109 opp u10 u8 u5 u14 u22
  have u34 : ¬ P 61 := fun opp => c103 opp u10 u8 u5 u14 u22
  have u35 : ¬ P 57 := fun opp => c97 opp u10 u8 u5 u14 u22
  have u36 : ¬ P 44 := fun opp => c2375 opp u9 u15
  have u37 : ¬ P 51 := fun opp => c2357 opp u9 u15
  have u38 : ¬ P 36 := fun opp => c2391 opp u9 u6
  have u39 : ¬ P 40 := fun opp => c2383 opp u9 u6
  have u40 : ¬ P 64 := fun opp => c2321 opp u8 u14
  have u41 : ¬ P 71 := fun opp => c2294 opp u8 u14
  have u42 : ¬ P 48 := fun opp => c2365 opp u6 u15
  have u43 : ¬ P 52 := fun opp => c2355 opp u6 u15
  have u44 : ¬ P 56 := fun opp => c2347 opp u8 u5
  have u45 : ¬ P 60 := fun opp => c2331 opp u8 u5
  have u46 : ¬ P 68 := fun opp => c2308 opp u5 u14
  have u47 : ¬ P 72 := fun opp => c2292 opp u5 u14
  have u48 : ¬ P 16 := fun opp => c35 opp u1
  have u49 : ¬ P 70 := fun opp => c2892 opp arg1 arg0 u0
  have u50 : ¬ P 66 := fun opp => c2894 opp arg1 arg0 u0
  have u51 : P 78 := Classical.byContradiction fun opp => c2901 opp arg0 arg1 arg2 arg3 arg4
  have u52 : ¬ P 62 := fun opp => c2797 u51 opp u10 arg3
  have u53 : ¬ P 42 := fun opp => c2798 u51 opp u10 u3
  have u54 : P 74 := Classical.byContradiction fun opp => c92 u18 u44 u35 arg2 u19 u45 u34 u52 u29 u40 u33 u50 u30 u46 u32 u49 u41 u47 u31 opp
  have u55 : ¬ P 54 := fun opp => c834 u54 opp
  have u56 : ¬ P 50 := fun opp => c2282 u54 opp u48
  exact c61 u11 u38 u28 arg0 u12 u39 u27 u53 u16 u36 u26 arg1 u17 u42 u25 u56 u37 u43 u24 u55

private theorem r2903 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c18 : C18 P)
    (c1809 : C1809 P)
    (c1793 : C1793 P)
    (c11 : C11 P)
    (c1811 : C1811 P)
    (c1795 : C1795 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c407 : C407 P)
    (c1480 : C1480 P)
    (c1468 : C1468 P)
    (c1482 : C1482 P)
    (c1470 : C1470 P)
    (c15 : C15 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c57 : C57 P)
    (c2899 : C2899 P)
    (c2900 : C2900 P)
    (c2902 : C2902 P)
    (c1014 : C1014 P)
    (c1027 : C1027 P)
    (c2459 : C2459 P)
    (c2597 : C2597 P)
    (c2599 : C2599 P)
    (c2854 : C2854 P)
    (c2855 : C2855 P)
    (c433 : C433 P)
    (c744 : C744 P)
    (c1049 : C1049 P)
    (c588 : C588 P)
    : C2903 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg32 arg33 arg34 arg35 arg36 arg37 arg38 arg39 arg40
  have u0 : ¬ P 27 := fun opp => c52 opp arg40
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 8 := fun opp => c16 opp u2
  have u4 : ¬ P 6 := fun opp => c13 opp u3
  have u5 : ¬ P 9 := fun opp => c18 opp arg39
  have u6 : ¬ P 196 := fun opp => c1809 opp u4 u5
  have u7 : ¬ P 200 := fun opp => c1793 opp u4 u5
  have u8 : ¬ P 5 := fun opp => c11 opp u4
  have u9 : ¬ P 195 := fun opp => c1811 opp u8 u5
  have u10 : ¬ P 199 := fun opp => c1795 opp u8 u5
  have u11 : ¬ P 12 := fun opp => c25 opp u2
  have u12 : ¬ P 11 := fun opp => c23 opp u11
  have u13 : ¬ P 10 := fun opp => c20 opp u12
  have u14 : ¬ P 273 := fun opp => c431 opp u13 u11 u2 u1 arg40
  have u15 : ¬ P 269 := fun opp => c425 opp u13 u11 u2 u1 arg40
  have u16 : ¬ P 265 := fun opp => c419 opp u13 u11 u2 u1 arg40
  have u17 : ¬ P 261 := fun opp => c413 opp u13 u11 u2 u1 arg40
  have u18 : ¬ P 257 := fun opp => c407 opp u13 u11 u2 u1 arg40
  have u19 : ¬ P 276 := fun opp => c1480 opp u11 arg39
  have u20 : ¬ P 280 := fun opp => c1468 opp u11 arg39
  have u21 : ¬ P 275 := fun opp => c1482 opp u12 arg39
  have u22 : ¬ P 279 := fun opp => c1470 opp u12 arg39
  have u23 : ¬ P 7 := fun opp => c15 opp u3
  have u24 : ¬ P 24 := fun opp => c47 opp u0
  have u25 : ¬ P 22 := fun opp => c44 opp u24
  have u26 : ¬ P 21 := fun opp => c43 opp u25
  have u27 : ¬ P 30 := fun opp => c57 opp arg40
  have u28 : ¬ P 58 := fun opp => c2899 opp arg0 u14 u15 u16 u17 u18 arg39 u1 u27
  have u29 : ¬ P 46 := fun opp => c2900 opp arg0 u6 u7 u9 u10 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 u19 u20 u21 u22 u25 u1
  have u30 : P 38 := Classical.byContradiction fun opp => c2902 opp u29 u28 u5 arg40
  have u31 : ¬ P 394 := fun opp => c1014 opp u30 arg1
  have u32 : ¬ P 390 := fun opp => c1027 opp u30 arg1
  have u33 : ¬ P 386 := fun opp => c2459 opp u30 arg1 u0
  have u34 : ¬ P 294 := fun opp => c2597 opp u30 arg0 u3
  have u35 : ¬ P 290 := fun opp => c2599 opp u30 arg0 u23
  have u36 : ¬ P 286 := fun opp => c2854 opp u30 arg0 u23 u1
  have u37 : ¬ P 282 := fun opp => c2855 opp u30 arg0 u23 u2
  have u38 : P 278 := Classical.byContradiction fun opp => c433 u21 u19 arg13 opp u22 u20 arg12 u37 arg18 arg16 arg11 u36 arg19 arg14 arg10 u35 arg17 arg15 arg9 u34
  have u39 : ¬ P 378 := fun opp => c744 opp u38
  have u40 : ¬ P 382 := fun opp => c1049 opp u38 u26
  exact c588 arg31 arg29 arg38 u39 arg32 arg30 arg37 u40 arg27 arg26 arg36 u33 arg28 arg24 arg35 u32 arg34 arg25 arg33 u31

private theorem r2904 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c18 : C18 P)
    (c1731 : C1731 P)
    (c1719 : C1719 P)
    (c15 : C15 P)
    (c1733 : C1733 P)
    (c1721 : C1721 P)
    (c38 : C38 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c338 : C338 P)
    (c332 : C332 P)
    (c326 : C326 P)
    (c320 : C320 P)
    (c314 : C314 P)
    (c1766 : C1766 P)
    (c1749 : C1749 P)
    (c1449 : C1449 P)
    (c1439 : C1439 P)
    (c25 : C25 P)
    (c1457 : C1457 P)
    (c1441 : C1441 P)
    (c23 : C23 P)
    (c1459 : C1459 P)
    (c1451 : C1451 P)
    (c1780 : C1780 P)
    (c1753 : C1753 P)
    (c1784 : C1784 P)
    (c1771 : C1771 P)
    (c1428 : C1428 P)
    (c1411 : C1411 P)
    (c28 : C28 P)
    (c1431 : C1431 P)
    (c1413 : C1413 P)
    (c6 : C6 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c1046 : C1046 P)
    (c43 : C43 P)
    (c1048 : C1048 P)
    (c1037 : C1037 P)
    (c1424 : C1424 P)
    (c2887 : C2887 P)
    (c56 : C56 P)
    (c1697 : C1697 P)
    (c1701 : C1701 P)
    (c1711 : C1711 P)
    (c1716 : C1716 P)
    (c1670 : C1670 P)
    (c1677 : C1677 P)
    (c1685 : C1685 P)
    (c1688 : C1688 P)
    (c1339 : C1339 P)
    (c1351 : C1351 P)
    (c1358 : C1358 P)
    (c1365 : C1365 P)
    (c1372 : C1372 P)
    (c1384 : C1384 P)
    (c1393 : C1393 P)
    (c1406 : C1406 P)
    (c1727 : C1727 P)
    (c2903 : C2903 P)
    (c1696 : C1696 P)
    (c1710 : C1710 P)
    (c1684 : C1684 P)
    (c1705 : C1705 P)
    (c1680 : C1680 P)
    (c1694 : C1694 P)
    (c1370 : C1370 P)
    (c1391 : C1391 P)
    (c1357 : C1357 P)
    (c1389 : C1389 P)
    (c1354 : C1354 P)
    (c1368 : C1368 P)
    (c340 : C340 P)
    (c464 : C464 P)
    (c1415 : C1415 P)
    : C2904 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21
  have u0 : ¬ P 27 := fun opp => c52 opp arg21
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 8 := fun opp => c16 opp u2
  have u4 : ¬ P 9 := fun opp => c18 opp arg19
  have u5 : ¬ P 216 := fun opp => c1731 opp u3 u4
  have u6 : ¬ P 220 := fun opp => c1719 opp u3 u4
  have u7 : ¬ P 7 := fun opp => c15 opp u3
  have u8 : ¬ P 215 := fun opp => c1733 opp u7 u4
  have u9 : ¬ P 219 := fun opp => c1721 opp u7 u4
  have u10 : ¬ P 18 := fun opp => c38 opp arg20
  have u11 : ¬ P 6 := fun opp => c13 opp u3
  have u12 : ¬ P 5 := fun opp => c11 opp u11
  have u13 : ¬ P 213 := fun opp => c338 opp u12 u11 u4 u10 arg20
  have u14 : ¬ P 209 := fun opp => c332 opp u12 u11 u4 u10 arg20
  have u15 : ¬ P 205 := fun opp => c326 opp u12 u11 u4 u10 arg20
  have u16 : ¬ P 201 := fun opp => c320 opp u12 u11 u4 u10 arg20
  have u17 : ¬ P 197 := fun opp => c314 opp u12 u11 u4 u10 arg20
  have u18 : ¬ P 208 := fun opp => c1766 opp u4 u10
  have u19 : ¬ P 212 := fun opp => c1749 opp u4 u10
  have u20 : ¬ P 288 := fun opp => c1449 opp arg19 u10
  have u21 : ¬ P 292 := fun opp => c1439 opp arg19 u10
  have u22 : ¬ P 12 := fun opp => c25 opp u2
  have u23 : ¬ P 284 := fun opp => c1457 opp u22 u10
  have u24 : ¬ P 291 := fun opp => c1441 opp u22 u10
  have u25 : ¬ P 11 := fun opp => c23 opp u22
  have u26 : ¬ P 283 := fun opp => c1459 opp u25 u10
  have u27 : ¬ P 287 := fun opp => c1451 opp u25 u10
  have u28 : ¬ P 204 := fun opp => c1780 opp u11 u10
  have u29 : ¬ P 211 := fun opp => c1753 opp u11 u10
  have u30 : ¬ P 203 := fun opp => c1784 opp u12 u10
  have u31 : ¬ P 207 := fun opp => c1771 opp u12 u10
  have u32 : ¬ P 296 := fun opp => c1428 opp u2 arg19
  have u33 : ¬ P 300 := fun opp => c1411 opp u2 arg19
  have u34 : ¬ P 13 := fun opp => c28 opp u2
  have u35 : ¬ P 295 := fun opp => c1431 opp u34 arg19
  have u36 : ¬ P 299 := fun opp => c1413 opp u34 arg19
  have u37 : ¬ P 3 := fun opp => c6 opp u11
  have u38 : ¬ P 24 := fun opp => c47 opp u0
  have u39 : ¬ P 22 := fun opp => c44 opp u38
  have u40 : ¬ P 384 := fun opp => c1046 opp u39 arg20
  have u41 : ¬ P 21 := fun opp => c43 opp u39
  have u42 : ¬ P 383 := fun opp => c1048 opp u41 arg20
  have u43 : ¬ P 387 := fun opp => c1037 opp u41 arg20
  have u44 : ¬ P 297 := fun opp => c1424 opp arg0 arg21
  have u45 : P 29 := Classical.byContradiction fun opp => c2887 opp arg0 arg1 arg20 u0
  have u46 : P 33 := Classical.byContradiction fun opp => c56 u45 opp
  have u47 : ¬ P 226 := fun opp => c1697 opp u45 u3
  have u48 : ¬ P 225 := fun opp => c1701 opp u45 u3
  have u49 : ¬ P 222 := fun opp => c1711 opp u45 u3
  have u50 : ¬ P 221 := fun opp => c1716 opp u45 u3
  have u51 : ¬ P 234 := fun opp => c1670 opp u45 u4
  have u52 : ¬ P 233 := fun opp => c1677 opp u45 u4
  have u53 : ¬ P 230 := fun opp => c1685 opp u45 u4
  have u54 : ¬ P 229 := fun opp => c1688 opp u45 u4
  have u55 : ¬ P 314 := fun opp => c1339 opp u46 arg19
  have u56 : ¬ P 313 := fun opp => c1351 opp u46 arg19
  have u57 : ¬ P 310 := fun opp => c1358 opp u46 arg19
  have u58 : ¬ P 309 := fun opp => c1365 opp u46 arg19
  have u59 : ¬ P 306 := fun opp => c1372 opp u46 u2
  have u60 : ¬ P 305 := fun opp => c1384 opp u46 u2
  have u61 : ¬ P 302 := fun opp => c1393 opp u46 u2
  have u62 : ¬ P 301 := fun opp => c1406 opp u46 u2
  have u63 : ¬ P 217 := fun opp => c1727 opp u46 u38
  have u64 : ¬ P 19 := fun opp => c2903 opp u45 u13 u14 u15 u16 u17 u18 u19 arg2 arg3 arg4 arg5 arg6 u20 u21 u23 u24 u26 u27 u28 u29 u30 u31 arg7 arg8 u40 u42 u43 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg21
  have u65 : ¬ P 227 := fun opp => c1696 opp u7 u64
  have u66 : ¬ P 223 := fun opp => c1710 opp u7 u64
  have u67 : ¬ P 231 := fun opp => c1684 opp u3 u64
  have u68 : ¬ P 224 := fun opp => c1705 opp u3 u64
  have u69 : ¬ P 232 := fun opp => c1680 opp u4 u64
  have u70 : ¬ P 228 := fun opp => c1694 opp u4 u64
  have u71 : ¬ P 307 := fun opp => c1370 opp u34 u64
  have u72 : ¬ P 303 := fun opp => c1391 opp u34 u64
  have u73 : ¬ P 311 := fun opp => c1357 opp u2 u64
  have u74 : ¬ P 304 := fun opp => c1389 opp u2 u64
  have u75 : ¬ P 312 := fun opp => c1354 opp arg19 u64
  have u76 : ¬ P 308 := fun opp => c1368 opp arg19 u64
  have u77 : P 218 := Classical.byContradiction fun opp => c340 u8 u5 u63 opp u9 u6 u50 u49 u66 u68 u48 u47 u65 u70 u54 u53 u67 u69 u52 u51
  have u78 : P 298 := Classical.byContradiction fun opp => c464 u35 u32 u44 opp u36 u33 u62 u61 u72 u74 u60 u59 u71 u76 u58 u57 u73 u75 u56 u55
  exact c1415 u78 u77 u37

private theorem r2907 (P : Nat → Prop)
    (c1332 : C1332 P)
    (c1309 : C1309 P)
    (c35 : C35 P)
    (c1335 : C1335 P)
    (c1311 : C1311 P)
    (c1267 : C1267 P)
    (c1289 : C1289 P)
    (c1249 : C1249 P)
    (c1287 : C1287 P)
    (c1246 : C1246 P)
    (c1265 : C1265 P)
    (c495 : C495 P)
    : C2907 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u0 : ¬ P 316 := fun opp => c1332 opp arg12 arg11
  have u1 : ¬ P 320 := fun opp => c1309 opp arg12 arg11
  have u2 : ¬ P 16 := fun opp => c35 opp arg12
  have u3 : ¬ P 315 := fun opp => c1335 opp u2 arg11
  have u4 : ¬ P 319 := fun opp => c1311 opp u2 arg11
  have u5 : ¬ P 327 := fun opp => c1267 opp u2 arg0
  have u6 : ¬ P 323 := fun opp => c1289 opp u2 arg0
  have u7 : ¬ P 331 := fun opp => c1249 opp arg12 arg0
  have u8 : ¬ P 324 := fun opp => c1287 opp arg12 arg0
  have u9 : ¬ P 332 := fun opp => c1246 opp arg11 arg0
  have u10 : ¬ P 328 := fun opp => c1265 opp arg11 arg0
  exact c495 u3 u0 arg1 arg2 u4 u1 arg3 arg4 u6 u8 arg5 arg6 u5 u10 arg7 arg8 u7 u9 arg9 arg10

private theorem r2911 (P : Nat → Prop)
    (c18 : C18 P)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c1068 : C1068 P)
    (c1058 : C1058 P)
    (c43 : C43 P)
    (c1070 : C1070 P)
    (c1060 : C1060 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c1304 : C1304 P)
    (c1290 : C1290 P)
    (c1282 : C1282 P)
    (c1268 : C1268 P)
    (c54 : C54 P)
    (c593 : C593 P)
    (c599 : C599 P)
    (c605 : C605 P)
    (c611 : C611 P)
    (c614 : C614 P)
    (c617 : C617 P)
    (c38 : C38 P)
    (c1024 : C1024 P)
    (c1035 : C1035 P)
    (c1046 : C1046 P)
    (c1037 : C1037 P)
    (c1048 : C1048 P)
    (c314 : C314 P)
    (c320 : C320 P)
    (c326 : C326 P)
    (c332 : C332 P)
    (c338 : C338 P)
    (c1753 : C1753 P)
    (c1780 : C1780 P)
    (c1451 : C1451 P)
    (c1459 : C1459 P)
    (c1441 : C1441 P)
    (c1457 : C1457 P)
    (c1439 : C1439 P)
    (c1449 : C1449 P)
    (c438 : C438 P)
    (c444 : C444 P)
    (c450 : C450 P)
    (c456 : C456 P)
    (c462 : C462 P)
    (c1226 : C1226 P)
    (c1242 : C1242 P)
    (c1250 : C1250 P)
    (c1262 : C1262 P)
    (c1771 : C1771 P)
    (c1784 : C1784 P)
    (c1749 : C1749 P)
    (c1766 : C1766 P)
    (c2904 : C2904 P)
    (c731 : C731 P)
    (c732 : C732 P)
    (c2907 : C2907 P)
    (c40 : C40 P)
    (c2903 : C2903 P)
    : C2911 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 9 := fun opp => c18 opp arg1
  have u1 : ¬ P 27 := fun opp => c52 opp arg3
  have u2 : ¬ P 17 := fun opp => c36 opp u1
  have u3 : ¬ P 14 := fun opp => c30 opp u2
  have u4 : ¬ P 8 := fun opp => c16 opp u3
  have u5 : ¬ P 6 := fun opp => c13 opp u4
  have u6 : ¬ P 5 := fun opp => c11 opp u5
  have u7 : ¬ P 24 := fun opp => c47 opp u1
  have u8 : ¬ P 22 := fun opp => c44 opp u7
  have u9 : ¬ P 376 := fun opp => c1068 opp u8 arg2
  have u10 : ¬ P 380 := fun opp => c1058 opp u8 arg2
  have u11 : ¬ P 21 := fun opp => c43 opp u8
  have u12 : ¬ P 375 := fun opp => c1070 opp u11 arg2
  have u13 : ¬ P 379 := fun opp => c1060 opp u11 arg2
  have u14 : ¬ P 12 := fun opp => c25 opp u3
  have u15 : ¬ P 11 := fun opp => c23 opp u14
  have u16 : ¬ P 321 := fun opp => c1304 opp arg4 u2
  have u17 : ¬ P 322 := fun opp => c1290 opp arg4 u2
  have u18 : ¬ P 325 := fun opp => c1282 opp arg4 u2
  have u19 : ¬ P 326 := fun opp => c1268 opp arg4 u2
  have u20 : ¬ P 28 := fun opp => c54 opp arg0
  have u21 : ¬ P 377 := fun opp => c593 opp u11 u8 arg2 u20 arg0
  have u22 : ¬ P 381 := fun opp => c599 opp u11 u8 arg2 u20 arg0
  have u23 : ¬ P 385 := fun opp => c605 opp u11 u8 arg2 u20 arg0
  have u24 : ¬ P 389 := fun opp => c611 opp u11 u8 arg2 u20 arg0
  have u25 : ¬ P 391 := fun opp => c614 opp u11 u8 arg2 u20 arg0
  have u26 : ¬ P 393 := fun opp => c617 opp u11 u8 arg2 u20 arg0
  have u27 : ¬ P 18 := fun opp => c38 opp u20
  have u28 : ¬ P 392 := fun opp => c1024 opp arg2 u20
  have u29 : ¬ P 388 := fun opp => c1035 opp arg2 u20
  have u30 : ¬ P 384 := fun opp => c1046 opp u8 u20
  have u31 : ¬ P 387 := fun opp => c1037 opp u11 u20
  have u32 : ¬ P 383 := fun opp => c1048 opp u11 u20
  have u33 : ¬ P 197 := fun opp => c314 opp u6 u5 u0 u27 u20
  have u34 : ¬ P 201 := fun opp => c320 opp u6 u5 u0 u27 u20
  have u35 : ¬ P 205 := fun opp => c326 opp u6 u5 u0 u27 u20
  have u36 : ¬ P 209 := fun opp => c332 opp u6 u5 u0 u27 u20
  have u37 : ¬ P 213 := fun opp => c338 opp u6 u5 u0 u27 u20
  have u38 : ¬ P 211 := fun opp => c1753 opp u5 u27
  have u39 : ¬ P 204 := fun opp => c1780 opp u5 u27
  have u40 : ¬ P 287 := fun opp => c1451 opp u15 u27
  have u41 : ¬ P 283 := fun opp => c1459 opp u15 u27
  have u42 : ¬ P 291 := fun opp => c1441 opp u14 u27
  have u43 : ¬ P 284 := fun opp => c1457 opp u14 u27
  have u44 : ¬ P 292 := fun opp => c1439 opp arg1 u27
  have u45 : ¬ P 288 := fun opp => c1449 opp arg1 u27
  have u46 : ¬ P 277 := fun opp => c438 opp u15 u14 arg1 u27 arg0
  have u47 : ¬ P 281 := fun opp => c444 opp u15 u14 arg1 u27 arg0
  have u48 : ¬ P 285 := fun opp => c450 opp u15 u14 arg1 u27 arg0
  have u49 : ¬ P 289 := fun opp => c456 opp u15 u14 arg1 u27 arg0
  have u50 : ¬ P 293 := fun opp => c462 opp u15 u14 arg1 u27 arg0
  have u51 : ¬ P 334 := fun opp => c1226 opp arg4 u27
  have u52 : ¬ P 333 := fun opp => c1242 opp arg4 u27
  have u53 : ¬ P 330 := fun opp => c1250 opp arg4 u27
  have u54 : ¬ P 329 := fun opp => c1262 opp arg4 u27
  have u55 : ¬ P 207 := fun opp => c1771 opp u6 u27
  have u56 : ¬ P 203 := fun opp => c1784 opp u6 u27
  have u57 : ¬ P 212 := fun opp => c1749 opp u0 u27
  have u58 : ¬ P 208 := fun opp => c1766 opp u0 u27
  have u59 : P 417 := Classical.byContradiction fun opp => c2904 arg4 opp u50 u49 u48 u47 u46 u29 u28 u9 u10 u12 u13 u26 u25 u24 u23 u22 u21 arg1 u20 arg3
  have u60 : ¬ P 318 := fun opp => c731 u59 opp
  have u61 : ¬ P 317 := fun opp => c732 u59 opp
  have u62 : P 19 := Classical.byContradiction fun opp => c2907 opp u61 u60 u16 u17 u18 u19 u54 u53 u52 u51 u27 u2
  have u63 : P 29 := Classical.byContradiction fun opp => c40 u62 opp
  exact c2903 u62 u63 u37 u36 u35 u34 u33 u58 u57 u50 u49 u48 u47 u46 u45 u44 u43 u42 u41 u40 u39 u38 u56 u55 u29 u28 u30 u32 u31 u9 u10 u12 u13 u26 u25 u24 u23 u22 u21 arg1 arg3

private theorem r2912 (P : Nat → Prop)
    (c1480 : C1480 P)
    (c1468 : C1468 P)
    (c23 : C23 P)
    (c1482 : C1482 P)
    (c1470 : C1470 P)
    (c1068 : C1068 P)
    (c1058 : C1058 P)
    (c43 : C43 P)
    (c1070 : C1070 P)
    (c1060 : C1060 P)
    (c38 : C38 P)
    (c1024 : C1024 P)
    (c1035 : C1035 P)
    (c1046 : C1046 P)
    (c1037 : C1037 P)
    (c1048 : C1048 P)
    (c1451 : C1451 P)
    (c1459 : C1459 P)
    (c1441 : C1441 P)
    (c1457 : C1457 P)
    (c1439 : C1439 P)
    (c1449 : C1449 P)
    (c433 : C433 P)
    (c744 : C744 P)
    (c745 : C745 P)
    (c1025 : C1025 P)
    (c1049 : C1049 P)
    (c1052 : C1052 P)
    (c588 : C588 P)
    : C2912 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19
  have u0 : ¬ P 276 := fun opp => c1480 opp arg18 arg16
  have u1 : ¬ P 280 := fun opp => c1468 opp arg18 arg16
  have u2 : ¬ P 11 := fun opp => c23 opp arg18
  have u3 : ¬ P 275 := fun opp => c1482 opp u2 arg16
  have u4 : ¬ P 279 := fun opp => c1470 opp u2 arg16
  have u5 : ¬ P 376 := fun opp => c1068 opp arg19 arg17
  have u6 : ¬ P 380 := fun opp => c1058 opp arg19 arg17
  have u7 : ¬ P 21 := fun opp => c43 opp arg19
  have u8 : ¬ P 375 := fun opp => c1070 opp u7 arg17
  have u9 : ¬ P 379 := fun opp => c1060 opp u7 arg17
  have u10 : ¬ P 18 := fun opp => c38 opp arg0
  have u11 : ¬ P 392 := fun opp => c1024 opp arg17 arg0
  have u12 : ¬ P 388 := fun opp => c1035 opp arg17 arg0
  have u13 : ¬ P 384 := fun opp => c1046 opp arg19 arg0
  have u14 : ¬ P 387 := fun opp => c1037 opp u7 arg0
  have u15 : ¬ P 383 := fun opp => c1048 opp u7 arg0
  have u16 : ¬ P 287 := fun opp => c1451 opp u2 u10
  have u17 : ¬ P 283 := fun opp => c1459 opp u2 u10
  have u18 : ¬ P 291 := fun opp => c1441 opp arg18 u10
  have u19 : ¬ P 284 := fun opp => c1457 opp arg18 u10
  have u20 : ¬ P 292 := fun opp => c1439 opp arg16 u10
  have u21 : ¬ P 288 := fun opp => c1449 opp arg16 u10
  have u22 : P 278 := Classical.byContradiction fun opp => c433 u3 u0 arg1 opp u4 u1 arg2 arg3 u17 u19 arg4 arg5 u16 u21 arg6 arg7 u18 u20 arg8 arg9
  have u23 : ¬ P 378 := fun opp => c744 opp u22
  have u24 : ¬ P 377 := fun opp => c745 opp u22
  have u25 : ¬ P 391 := fun opp => c1025 opp u22 arg0
  have u26 : ¬ P 382 := fun opp => c1049 opp u22 u7
  have u27 : ¬ P 381 := fun opp => c1052 opp u22 u7
  exact c588 u8 u5 u24 u23 u9 u6 u27 u26 u15 u13 arg10 arg11 u14 u12 arg12 arg13 u25 u11 arg14 arg15

private theorem r2913 (P : Nat → Prop)
    (c18 : C18 P)
    (c1809 : C1809 P)
    (c1793 : C1793 P)
    (c11 : C11 P)
    (c1811 : C1811 P)
    (c1795 : C1795 P)
    (c1480 : C1480 P)
    (c1468 : C1468 P)
    (c23 : C23 P)
    (c1482 : C1482 P)
    (c1470 : C1470 P)
    (c6 : C6 P)
    (c1753 : C1753 P)
    (c1780 : C1780 P)
    (c1451 : C1451 P)
    (c1459 : C1459 P)
    (c1441 : C1441 P)
    (c1457 : C1457 P)
    (c1439 : C1439 P)
    (c1449 : C1449 P)
    (c1771 : C1771 P)
    (c1784 : C1784 P)
    (c1749 : C1749 P)
    (c1766 : C1766 P)
    (c309 : C309 P)
    (c433 : C433 P)
    (c1472 : C1472 P)
    : C2913 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21
  have u0 : ¬ P 9 := fun opp => c18 opp arg19
  have u1 : ¬ P 196 := fun opp => c1809 opp arg20 u0
  have u2 : ¬ P 200 := fun opp => c1793 opp arg20 u0
  have u3 : ¬ P 5 := fun opp => c11 opp arg20
  have u4 : ¬ P 195 := fun opp => c1811 opp u3 u0
  have u5 : ¬ P 199 := fun opp => c1795 opp u3 u0
  have u6 : ¬ P 276 := fun opp => c1480 opp arg21 arg19
  have u7 : ¬ P 280 := fun opp => c1468 opp arg21 arg19
  have u8 : ¬ P 11 := fun opp => c23 opp arg21
  have u9 : ¬ P 275 := fun opp => c1482 opp u8 arg19
  have u10 : ¬ P 279 := fun opp => c1470 opp u8 arg19
  have u11 : ¬ P 3 := fun opp => c6 opp arg20
  have u12 : ¬ P 211 := fun opp => c1753 opp arg20 arg0
  have u13 : ¬ P 204 := fun opp => c1780 opp arg20 arg0
  have u14 : ¬ P 287 := fun opp => c1451 opp u8 arg0
  have u15 : ¬ P 283 := fun opp => c1459 opp u8 arg0
  have u16 : ¬ P 291 := fun opp => c1441 opp arg21 arg0
  have u17 : ¬ P 284 := fun opp => c1457 opp arg21 arg0
  have u18 : ¬ P 292 := fun opp => c1439 opp arg19 arg0
  have u19 : ¬ P 288 := fun opp => c1449 opp arg19 arg0
  have u20 : ¬ P 207 := fun opp => c1771 opp u3 arg0
  have u21 : ¬ P 203 := fun opp => c1784 opp u3 arg0
  have u22 : ¬ P 212 := fun opp => c1749 opp u0 arg0
  have u23 : ¬ P 208 := fun opp => c1766 opp u0 arg0
  have u24 : P 198 := Classical.byContradiction fun opp => c309 u4 u1 arg10 opp u5 u2 arg1 arg2 u21 u13 arg3 arg4 u20 u23 arg5 arg6 u12 u22 arg7 arg8
  have u25 : P 278 := Classical.byContradiction fun opp => c433 u9 u6 arg9 opp u10 u7 arg11 arg12 u15 u17 arg13 arg14 u14 u19 arg15 arg16 u16 u18 arg17 arg18
  exact c1472 u25 u24 u11

private theorem r2914 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c1910 : C1910 P)
    (c1892 : C1892 P)
    (c283 : C283 P)
    (c1879 : C1879 P)
    (c1859 : C1859 P)
    (c307 : C307 P)
    (c301 : C301 P)
    (c295 : C295 P)
    (c289 : C289 P)
    (c1872 : C1872 P)
    (c1838 : C1838 P)
    (c6 : C6 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1853 : C1853 P)
    (c1831 : C1831 P)
    (c1908 : C1908 P)
    (c1890 : C1890 P)
    (c804 : C804 P)
    (c1813 : C1813 P)
    (c1860 : C1860 P)
    (c1880 : C1880 P)
    (c2870 : C2870 P)
    (c278 : C278 P)
    : C2914 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 17 := fun opp => c36 opp arg2
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 8 := fun opp => c16 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 5 := fun opp => c11 opp u3
  have u5 : ¬ P 4 := fun opp => c8 opp u4
  have u6 : ¬ P 175 := fun opp => c1910 opp u5 u2
  have u7 : ¬ P 179 := fun opp => c1892 opp u5 u2
  have u8 : ¬ P 177 := fun opp => c283 opp u5 u3 u2 u0 arg2
  have u9 : ¬ P 183 := fun opp => c1879 opp u5 u0
  have u10 : ¬ P 187 := fun opp => c1859 opp u5 u0
  have u11 : ¬ P 193 := fun opp => c307 opp u5 u3 u2 u0 arg2
  have u12 : ¬ P 189 := fun opp => c301 opp u5 u3 u2 u0 arg2
  have u13 : ¬ P 185 := fun opp => c295 opp u5 u3 u2 u0 arg2
  have u14 : ¬ P 181 := fun opp => c289 opp u5 u3 u2 u0 arg2
  have u15 : ¬ P 184 := fun opp => c1872 opp u3 u0
  have u16 : ¬ P 191 := fun opp => c1838 opp u3 u0
  have u17 : ¬ P 3 := fun opp => c6 opp u3
  have u18 : ¬ P 24 := fun opp => c47 opp arg2
  have u19 : ¬ P 22 := fun opp => c44 opp u18
  have u20 : ¬ P 21 := fun opp => c43 opp u19
  have u21 : ¬ P 20 := fun opp => c41 opp u20
  have u22 : ¬ P 188 := fun opp => c1853 opp u2 u0
  have u23 : ¬ P 192 := fun opp => c1831 opp u2 u0
  have u24 : ¬ P 176 := fun opp => c1908 opp u3 u2
  have u25 : ¬ P 180 := fun opp => c1890 opp u3 u2
  have u26 : ¬ P 190 := fun opp => c804 opp arg0
  have u27 : ¬ P 194 := fun opp => c1813 opp arg0 arg2
  have u28 : ¬ P 186 := fun opp => c1860 opp arg0 u0
  have u29 : ¬ P 182 := fun opp => c1880 opp arg0 u2
  have u30 : ¬ P 178 := fun opp => c2870 opp arg0 arg1 u17 u21
  exact c278 u6 u24 u8 u30 u7 u25 u14 u29 u9 u15 u13 u28 u10 u22 u12 u26 u16 u23 u11 u27

private theorem r2915 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c407 : C407 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c1521 : C1521 P)
    (c1533 : C1533 P)
    (c402 : C402 P)
    (c779 : C779 P)
    : C2915 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 27 := fun opp => c52 opp arg3
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 12 := fun opp => c25 opp u2
  have u4 : ¬ P 11 := fun opp => c23 opp u3
  have u5 : ¬ P 10 := fun opp => c20 opp u4
  have u6 : ¬ P 255 := fun opp => c1566 opp u5 u2
  have u7 : ¬ P 259 := fun opp => c1543 opp u5 u2
  have u8 : ¬ P 273 := fun opp => c431 opp u5 u3 u2 u1 arg3
  have u9 : ¬ P 269 := fun opp => c425 opp u5 u3 u2 u1 arg3
  have u10 : ¬ P 265 := fun opp => c419 opp u5 u3 u2 u1 arg3
  have u11 : ¬ P 261 := fun opp => c413 opp u5 u3 u2 u1 arg3
  have u12 : ¬ P 257 := fun opp => c407 opp u5 u3 u2 u1 arg3
  have u13 : ¬ P 263 := fun opp => c1532 opp u5 u1
  have u14 : ¬ P 267 := fun opp => c1520 opp u5 u1
  have u15 : ¬ P 264 := fun opp => c1530 opp u3 u1
  have u16 : ¬ P 271 := fun opp => c1506 opp u3 u1
  have u17 : ¬ P 256 := fun opp => c1564 opp u3 u2
  have u18 : ¬ P 260 := fun opp => c1541 opp u3 u2
  have u19 : ¬ P 268 := fun opp => c1518 opp u2 u1
  have u20 : ¬ P 272 := fun opp => c1504 opp u2 u1
  have u21 : ¬ P 266 := fun opp => c1521 opp arg0 u1
  have u22 : ¬ P 262 := fun opp => c1533 opp arg0 u2
  have u23 : P 270 := Classical.byContradiction fun opp => c402 u6 u17 u12 arg2 u7 u18 u11 u22 u13 u15 u10 u21 u14 u19 u9 opp u16 u20 u8 arg1
  exact c779 u23 arg0

private theorem r2916 (P : Nat → Prop)
    (c2914 : C2914 P)
    (c2888 : C2888 P)
    : C2916 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 86 := fun opp => c2914 opp arg0 arg3
  exact c2888 arg0 u0 arg1 arg2 arg3

private theorem r2917 (P : Nat → Prop)
    (c2200 : C2200 P)
    (c2219 : C2219 P)
    (c2788 : C2788 P)
    (c123 : C123 P)
    : C2917 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20
  have u0 : ¬ P 94 := fun opp => c2200 opp arg0 arg20
  have u1 : ¬ P 90 := fun opp => c2219 opp arg0 arg3
  have u2 : ¬ P 86 := fun opp => c2788 opp arg0 arg3 arg19
  exact c123 arg4 arg15 arg12 arg2 arg5 arg16 arg11 arg1 arg6 arg13 arg10 u2 arg7 arg17 arg9 u1 arg14 arg18 arg8 u0

private theorem r2918 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c35 : C35 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c15 : C15 P)
    (c13 : C13 P)
    (c11 : C11 P)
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
    (c28 : C28 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c57 : C57 P)
    (c400 : C400 P)
    (c394 : C394 P)
    (c388 : C388 P)
    (c382 : C382 P)
    (c376 : C376 P)
    (c1620 : C1620 P)
    (c1600 : C1600 P)
    (c1958 : C1958 P)
    (c1928 : C1928 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c1618 : C1618 P)
    (c1584 : C1584 P)
    (c1943 : C1943 P)
    (c1925 : C1925 P)
    (c1985 : C1985 P)
    (c1969 : C1969 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1598 : C1598 P)
    (c1582 : C1582 P)
    (c811 : C811 P)
    (c1587 : C1587 P)
    (c1624 : C1624 P)
    (c1913 : C1913 P)
    (c1948 : C1948 P)
    (c1962 : C1962 P)
    (c2652 : C2652 P)
    (c371 : C371 P)
    (c247 : C247 P)
    (c1646 : C1646 P)
    : C2918 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 27 := fun opp => c52 opp arg2
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 16 := fun opp => c35 opp u1
  have u3 : ¬ P 14 := fun opp => c30 opp u1
  have u4 : ¬ P 8 := fun opp => c16 opp u3
  have u5 : ¬ P 7 := fun opp => c15 opp u4
  have u6 : ¬ P 6 := fun opp => c13 opp u4
  have u7 : ¬ P 5 := fun opp => c11 opp u6
  have u8 : ¬ P 26 := fun opp => c51 opp u0
  have u9 : ¬ P 4 := fun opp => c8 opp u7
  have u10 : ¬ P 157 := fun opp => c252 opp u9 u7 u5 u2 u8
  have u11 : ¬ P 155 := fun opp => c1987 opp u9 u5
  have u12 : ¬ P 159 := fun opp => c1971 opp u9 u5
  have u13 : ¬ P 163 := fun opp => c1960 opp u9 u2
  have u14 : ¬ P 167 := fun opp => c1946 opp u9 u2
  have u15 : ¬ P 173 := fun opp => c276 opp u9 u7 u5 u2 u8
  have u16 : ¬ P 169 := fun opp => c270 opp u9 u7 u5 u2 u8
  have u17 : ¬ P 165 := fun opp => c264 opp u9 u7 u5 u2 u8
  have u18 : ¬ P 161 := fun opp => c258 opp u9 u7 u5 u2 u8
  have u19 : ¬ P 13 := fun opp => c28 opp u3
  have u20 : ¬ P 12 := fun opp => c25 opp u3
  have u21 : ¬ P 11 := fun opp => c23 opp u20
  have u22 : ¬ P 10 := fun opp => c20 opp u21
  have u23 : ¬ P 235 := fun opp => c1669 opp u22 u19
  have u24 : ¬ P 239 := fun opp => c1643 opp u22 u19
  have u25 : ¬ P 30 := fun opp => c57 opp arg2
  have u26 : ¬ P 253 := fun opp => c400 opp u22 u21 u19 u2 u25
  have u27 : ¬ P 249 := fun opp => c394 opp u22 u21 u19 u2 u25
  have u28 : ¬ P 245 := fun opp => c388 opp u22 u21 u19 u2 u25
  have u29 : ¬ P 241 := fun opp => c382 opp u22 u21 u19 u2 u25
  have u30 : ¬ P 237 := fun opp => c376 opp u22 u21 u19 u2 u25
  have u31 : ¬ P 243 := fun opp => c1620 opp u22 u2
  have u32 : ¬ P 247 := fun opp => c1600 opp u22 u2
  have u33 : ¬ P 164 := fun opp => c1958 opp u7 u2
  have u34 : ¬ P 171 := fun opp => c1928 opp u7 u2
  have u35 : ¬ P 3 := fun opp => c6 opp u6
  have u36 : ¬ P 2 := fun opp => c5 opp u35
  have u37 : ¬ P 244 := fun opp => c1618 opp u21 u2
  have u38 : ¬ P 251 := fun opp => c1584 opp u21 u2
  have u39 : ¬ P 168 := fun opp => c1943 opp u5 u2
  have u40 : ¬ P 172 := fun opp => c1925 opp u5 u2
  have u41 : ¬ P 156 := fun opp => c1985 opp u7 u5
  have u42 : ¬ P 160 := fun opp => c1969 opp u7 u5
  have u43 : ¬ P 24 := fun opp => c47 opp u0
  have u44 : ¬ P 22 := fun opp => c44 opp u43
  have u45 : ¬ P 21 := fun opp => c43 opp u44
  have u46 : ¬ P 20 := fun opp => c41 opp u45
  have u47 : ¬ P 236 := fun opp => c1667 opp u21 u19
  have u48 : ¬ P 240 := fun opp => c1641 opp u21 u19
  have u49 : ¬ P 248 := fun opp => c1598 opp u19 u2
  have u50 : ¬ P 252 := fun opp => c1582 opp u19 u2
  have u51 : ¬ P 170 := fun opp => c811 opp arg0
  have u52 : ¬ P 250 := fun opp => c1587 opp arg0 u46
  have u53 : ¬ P 242 := fun opp => c1624 opp arg0 u46
  have u54 : ¬ P 174 := fun opp => c1913 opp arg0 u8
  have u55 : ¬ P 166 := fun opp => c1948 opp arg0 u2
  have u56 : ¬ P 162 := fun opp => c1962 opp arg0 u5
  have u57 : ¬ P 246 := fun opp => c2652 opp arg0 u2 u46
  have u58 : P 238 := Classical.byContradiction fun opp => c371 u23 u47 u30 opp u24 u48 u29 u53 u31 u37 u28 u57 u32 u49 u27 u52 u38 u50 u26 arg1
  have u59 : P 158 := Classical.byContradiction fun opp => c247 u11 u41 u10 opp u12 u42 u18 u56 u13 u33 u17 u55 u14 u39 u16 u51 u34 u40 u15 u54
  exact c1646 u58 u59 u36

private theorem r2919 (P : Nat → Prop)
    (c39 : C39 P)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c152 : C152 P)
    (c146 : C146 P)
    (c140 : C140 P)
    (c134 : C134 P)
    (c128 : C128 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c20 : C20 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c407 : C407 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c15 : C15 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c35 : C35 P)
    (c1486 : C1486 P)
    (c1571 : C1571 P)
    (c2268 : C2268 P)
    (c2915 : C2915 P)
    (c2916 : C2916 P)
    (c2917 : C2917 P)
    (c2918 : C2918 P)
    (c92 : C92 P)
    (c1508 : C1508 P)
    (c2612 : C2612 P)
    (c2616 : C2616 P)
    (c402 : C402 P)
    : C2919 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 19 := Classical.byContradiction fun opp => c39 arg3 opp
  have u1 : ¬ P 27 := fun opp => c52 opp arg4
  have u2 : ¬ P 17 := fun opp => c36 opp u1
  have u3 : ¬ P 14 := fun opp => c30 opp u2
  have u4 : ¬ P 8 := fun opp => c16 opp u3
  have u5 : ¬ P 6 := fun opp => c13 opp u4
  have u6 : ¬ P 5 := fun opp => c11 opp u5
  have u7 : ¬ P 3 := fun opp => c6 opp u5
  have u8 : ¬ P 2 := fun opp => c5 opp u7
  have u9 : ¬ P 1 := fun opp => c3 opp u8
  have u10 : ¬ P 0 := fun opp => c1 opp u9
  have u11 : ¬ P 55 := fun opp => c2349 opp u10 u6
  have u12 : ¬ P 59 := fun opp => c2333 opp u10 u6
  have u13 : ¬ P 12 := fun opp => c25 opp u3
  have u14 : ¬ P 11 := fun opp => c23 opp u13
  have u15 : ¬ P 63 := fun opp => c2323 opp u10 u14
  have u16 : ¬ P 67 := fun opp => c2310 opp u10 u14
  have u17 : ¬ P 75 := fun opp => c2281 opp u10 u5
  have u18 : ¬ P 79 := fun opp => c2265 opp u10 u5
  have u19 : ¬ P 24 := fun opp => c47 opp u1
  have u20 : ¬ P 22 := fun opp => c44 opp u19
  have u21 : ¬ P 21 := fun opp => c43 opp u20
  have u22 : ¬ P 73 := fun opp => c121 opp u10 u8 u6 u14 u21
  have u23 : ¬ P 69 := fun opp => c115 opp u10 u8 u6 u14 u21
  have u24 : ¬ P 65 := fun opp => c109 opp u10 u8 u6 u14 u21
  have u25 : ¬ P 61 := fun opp => c103 opp u10 u8 u6 u14 u21
  have u26 : ¬ P 57 := fun opp => c97 opp u10 u8 u6 u14 u21
  have u27 : ¬ P 83 := fun opp => c2253 opp u10 u13
  have u28 : ¬ P 87 := fun opp => c2238 opp u10 u13
  have u29 : ¬ P 93 := fun opp => c152 opp u10 u7 u5 u13 u20
  have u30 : ¬ P 89 := fun opp => c146 opp u10 u7 u5 u13 u20
  have u31 : ¬ P 85 := fun opp => c140 opp u10 u7 u5 u13 u20
  have u32 : ¬ P 81 := fun opp => c134 opp u10 u7 u5 u13 u20
  have u33 : ¬ P 77 := fun opp => c128 opp u10 u7 u5 u13 u20
  have u34 : ¬ P 64 := fun opp => c2321 opp u8 u14
  have u35 : ¬ P 71 := fun opp => c2294 opp u8 u14
  have u36 : ¬ P 10 := fun opp => c20 opp u14
  have u37 : ¬ P 255 := fun opp => c1566 opp u36 u3
  have u38 : ¬ P 259 := fun opp => c1543 opp u36 u3
  have u39 : ¬ P 273 := fun opp => c431 opp u36 u13 u3 u2 arg4
  have u40 : ¬ P 269 := fun opp => c425 opp u36 u13 u3 u2 arg4
  have u41 : ¬ P 265 := fun opp => c419 opp u36 u13 u3 u2 arg4
  have u42 : ¬ P 261 := fun opp => c413 opp u36 u13 u3 u2 arg4
  have u43 : ¬ P 257 := fun opp => c407 opp u36 u13 u3 u2 arg4
  have u44 : ¬ P 263 := fun opp => c1532 opp u36 u2
  have u45 : ¬ P 267 := fun opp => c1520 opp u36 u2
  have u46 : ¬ P 56 := fun opp => c2347 opp u8 u6
  have u47 : ¬ P 60 := fun opp => c2331 opp u8 u6
  have u48 : ¬ P 84 := fun opp => c2251 opp u7 u13
  have u49 : ¬ P 91 := fun opp => c2217 opp u7 u13
  have u50 : ¬ P 68 := fun opp => c2308 opp u6 u14
  have u51 : ¬ P 72 := fun opp => c2292 opp u6 u14
  have u52 : ¬ P 76 := fun opp => c2279 opp u7 u5
  have u53 : ¬ P 80 := fun opp => c2263 opp u7 u5
  have u54 : ¬ P 264 := fun opp => c1530 opp u13 u2
  have u55 : ¬ P 271 := fun opp => c1506 opp u13 u2
  have u56 : ¬ P 88 := fun opp => c2235 opp u5 u13
  have u57 : ¬ P 92 := fun opp => c2214 opp u5 u13
  have u58 : ¬ P 7 := fun opp => c15 opp u4
  have u59 : ¬ P 256 := fun opp => c1564 opp u13 u3
  have u60 : ¬ P 260 := fun opp => c1541 opp u13 u3
  have u61 : ¬ P 268 := fun opp => c1518 opp u3 u2
  have u62 : ¬ P 272 := fun opp => c1504 opp u3 u2
  have u63 : ¬ P 16 := fun opp => c35 opp u2
  have u64 : ¬ P 274 := fun opp => c1486 opp arg0 u4
  have u65 : ¬ P 254 := fun opp => c1571 opp arg0 u58
  have u66 : ¬ P 78 := fun opp => c2268 opp arg0 u4
  have u67 : ¬ P 82 := fun opp => c2915 opp u64 arg1 arg4
  have u68 : ¬ P 74 := fun opp => c2916 opp u67 u66 u1
  have u69 : ¬ P 70 := fun opp => c2917 opp u67 u66 arg3 u17 u18 u27 u28 u29 u30 u31 u32 u33 u48 u49 u52 u53 u56 u57 u13 u63
  have u70 : ¬ P 66 := fun opp => c2918 opp u65 arg4
  have u71 : P 62 := Classical.byContradiction fun opp => c92 u11 u46 u26 arg2 u12 u47 u25 opp u15 u34 u24 u70 u16 u50 u23 u69 u35 u51 u22 u68
  have u72 : ¬ P 270 := fun opp => c1508 opp u71 u0
  have u73 : ¬ P 266 := fun opp => c2612 opp u71 arg3 u63
  have u74 : ¬ P 262 := fun opp => c2616 opp u71 u0 u3
  exact c402 u37 u59 u43 arg1 u38 u60 u42 u74 u44 u54 u41 u73 u45 u61 u40 u72 u55 u62 u39 u64

private theorem r2920 (P : Nat → Prop)
    (c39 : C39 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c1508 : C1508 P)
    (c2612 : C2612 P)
    (c2616 : C2616 P)
    (c402 : C402 P)
    : C2920 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16
  have u0 : P 19 := Classical.byContradiction fun opp => c39 arg3 opp
  have u1 : ¬ P 12 := fun opp => c25 opp arg16
  have u2 : ¬ P 11 := fun opp => c23 opp u1
  have u3 : ¬ P 10 := fun opp => c20 opp u2
  have u4 : ¬ P 255 := fun opp => c1566 opp u3 arg16
  have u5 : ¬ P 259 := fun opp => c1543 opp u3 arg16
  have u6 : ¬ P 256 := fun opp => c1564 opp u1 arg16
  have u7 : ¬ P 260 := fun opp => c1541 opp u1 arg16
  have u8 : ¬ P 270 := fun opp => c1508 opp arg0 u0
  have u9 : ¬ P 266 := fun opp => c2612 opp arg0 arg3 arg15
  have u10 : ¬ P 262 := fun opp => c2616 opp arg0 u0 arg16
  exact c402 u4 u6 arg8 arg2 u5 u7 arg7 u10 arg9 arg11 arg6 u9 arg10 arg13 arg5 u8 arg12 arg14 arg4 arg1

private theorem r2921 (P : Nat → Prop)
    (c52 : C52 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2059 : C2059 P)
    (c2049 : C2049 P)
    (c20 : C20 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c407 : C407 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c28 : C28 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c35 : C35 P)
    (c2919 : C2919 P)
    (c2902 : C2902 P)
    (c1485 : C1485 P)
    (c2240 : C2240 P)
    (c2311 : C2311 P)
    (c2803 : C2803 P)
    (c2915 : C2915 P)
    (c2920 : C2920 P)
    (c92 : C92 P)
    (c1989 : C1989 P)
    (c2010 : C2010 P)
    (c2750 : C2750 P)
    (c2753 : C2753 P)
    (c2888 : C2888 P)
    (c216 : C216 P)
    (c2051 : C2051 P)
    : C2921 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15
  have u0 : ¬ P 27 := fun opp => c52 opp arg15
  have u1 : ¬ P 17 := fun opp => c36 opp u0
  have u2 : ¬ P 14 := fun opp => c30 opp u1
  have u3 : ¬ P 8 := fun opp => c16 opp u2
  have u4 : ¬ P 6 := fun opp => c13 opp u3
  have u5 : ¬ P 5 := fun opp => c11 opp u4
  have u6 : ¬ P 3 := fun opp => c6 opp u4
  have u7 : ¬ P 2 := fun opp => c5 opp u6
  have u8 : ¬ P 1 := fun opp => c3 opp u7
  have u9 : ¬ P 0 := fun opp => c1 opp u8
  have u10 : ¬ P 55 := fun opp => c2349 opp u9 u5
  have u11 : ¬ P 59 := fun opp => c2333 opp u9 u5
  have u12 : ¬ P 12 := fun opp => c25 opp u2
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 63 := fun opp => c2323 opp u9 u13
  have u15 : ¬ P 67 := fun opp => c2310 opp u9 u13
  have u16 : ¬ P 24 := fun opp => c47 opp u0
  have u17 : ¬ P 22 := fun opp => c44 opp u16
  have u18 : ¬ P 21 := fun opp => c43 opp u17
  have u19 : ¬ P 73 := fun opp => c121 opp u9 u7 u5 u13 u18
  have u20 : ¬ P 69 := fun opp => c115 opp u9 u7 u5 u13 u18
  have u21 : ¬ P 65 := fun opp => c109 opp u9 u7 u5 u13 u18
  have u22 : ¬ P 61 := fun opp => c103 opp u9 u7 u5 u13 u18
  have u23 : ¬ P 57 := fun opp => c97 opp u9 u7 u5 u13 u18
  have u24 : ¬ P 64 := fun opp => c2321 opp u7 u13
  have u25 : ¬ P 71 := fun opp => c2294 opp u7 u13
  have u26 : ¬ P 136 := fun opp => c2058 opp u6 arg14
  have u27 : ¬ P 140 := fun opp => c2048 opp u6 arg14
  have u28 : ¬ P 135 := fun opp => c2059 opp u7 arg14
  have u29 : ¬ P 139 := fun opp => c2049 opp u7 arg14
  have u30 : ¬ P 10 := fun opp => c20 opp u13
  have u31 : ¬ P 273 := fun opp => c431 opp u30 u12 u2 u1 arg15
  have u32 : ¬ P 269 := fun opp => c425 opp u30 u12 u2 u1 arg15
  have u33 : ¬ P 265 := fun opp => c419 opp u30 u12 u2 u1 arg15
  have u34 : ¬ P 261 := fun opp => c413 opp u30 u12 u2 u1 arg15
  have u35 : ¬ P 257 := fun opp => c407 opp u30 u12 u2 u1 arg15
  have u36 : ¬ P 263 := fun opp => c1532 opp u30 u1
  have u37 : ¬ P 267 := fun opp => c1520 opp u30 u1
  have u38 : ¬ P 56 := fun opp => c2347 opp u7 u5
  have u39 : ¬ P 60 := fun opp => c2331 opp u7 u5
  have u40 : ¬ P 68 := fun opp => c2308 opp u5 u13
  have u41 : ¬ P 72 := fun opp => c2292 opp u5 u13
  have u42 : ¬ P 264 := fun opp => c1530 opp u12 u1
  have u43 : ¬ P 271 := fun opp => c1506 opp u12 u1
  have u44 : ¬ P 13 := fun opp => c28 opp u2
  have u45 : ¬ P 268 := fun opp => c1518 opp u2 u1
  have u46 : ¬ P 272 := fun opp => c1504 opp u2 u1
  have u47 : ¬ P 16 := fun opp => c35 opp u1
  have u48 : ¬ P 38 := fun opp => c2919 opp arg0 arg1 arg2 arg15
  have u49 : P 46 := Classical.byContradiction fun opp => c2902 u48 opp arg1 arg14 arg15
  have u50 : ¬ P 274 := fun opp => c1485 opp u49 u17
  have u51 : ¬ P 86 := fun opp => c2240 opp u49 u2
  have u52 : ¬ P 66 := fun opp => c2311 opp u49 u44
  have u53 : ¬ P 70 := fun opp => c2803 opp u49 u13 u44
  have u54 : ¬ P 82 := fun opp => c2915 opp u50 arg0 arg15
  have u55 : ¬ P 62 := fun opp => c2920 opp u50 arg0 arg2 u31 u32 u33 u34 u35 u36 u37 u42 u43 u45 u46 u47 u2
  have u56 : P 74 := Classical.byContradiction fun opp => c92 u10 u38 u23 arg1 u11 u39 u22 u55 u14 u24 u21 u52 u15 u40 u20 u53 u25 u41 u19 opp
  have u57 : ¬ P 154 := fun opp => c1989 opp u56 arg2
  have u58 : ¬ P 150 := fun opp => c2010 opp u56 arg2
  have u59 : ¬ P 146 := fun opp => c2750 opp u56 arg2 u12
  have u60 : ¬ P 142 := fun opp => c2753 opp u56 arg2 u4
  have u61 : P 78 := Classical.byContradiction fun opp => c2888 u56 u51 u54 opp u0
  have u62 : P 138 := Classical.byContradiction fun opp => c216 u28 u26 arg9 opp u29 u27 arg8 u60 arg3 arg12 arg7 u59 arg4 arg10 arg6 u58 arg13 arg11 arg5 u57
  exact c2051 u62 u61 u13

private theorem r2922 (P : Nat → Prop)
    (c1567 : C1567 P)
    (c1585 : C1585 P)
    (c2650 : C2650 P)
    (c2664 : C2664 P)
    (c371 : C371 P)
    : C2922 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19
  have u0 : ¬ P 254 := fun opp => c1567 opp arg0 arg19
  have u1 : ¬ P 250 := fun opp => c1585 opp arg0 arg11
  have u2 : ¬ P 246 := fun opp => c2650 opp arg0 arg11 arg14
  have u3 : ¬ P 242 := fun opp => c2664 opp arg0 arg11 arg14
  exact c371 arg2 arg15 arg8 arg1 arg3 arg16 arg7 u3 arg9 arg12 arg6 u2 arg10 arg17 arg5 u1 arg13 arg18 arg4 u0

private theorem r2923 (P : Nat → Prop)
    (c36 : C36 P)
    (c30 : C30 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c16 : C16 P)
    (c13 : C13 P)
    (c1989 : C1989 P)
    (c2010 : C2010 P)
    (c2750 : C2750 P)
    (c2753 : C2753 P)
    (c2914 : C2914 P)
    (c2888 : C2888 P)
    (c216 : C216 P)
    (c2051 : C2051 P)
    : C2923 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18
  have u0 : ¬ P 17 := fun opp => c36 opp arg18
  have u1 : ¬ P 14 := fun opp => c30 opp u0
  have u2 : ¬ P 12 := fun opp => c25 opp u1
  have u3 : ¬ P 11 := fun opp => c23 opp u2
  have u4 : ¬ P 8 := fun opp => c16 opp u1
  have u5 : ¬ P 6 := fun opp => c13 opp u4
  have u6 : ¬ P 154 := fun opp => c1989 opp arg0 arg2
  have u7 : ¬ P 150 := fun opp => c2010 opp arg0 arg2
  have u8 : ¬ P 146 := fun opp => c2750 opp arg0 arg2 u2
  have u9 : ¬ P 142 := fun opp => c2753 opp arg0 arg2 u5
  have u10 : ¬ P 86 := fun opp => c2914 opp arg0 arg18
  have u11 : P 78 := Classical.byContradiction fun opp => c2888 arg0 u10 arg1 opp arg18
  have u12 : P 138 := Classical.byContradiction fun opp => c216 arg12 arg10 arg9 opp arg13 arg11 arg8 u9 arg3 arg16 arg7 u8 arg4 arg14 arg6 u7 arg17 arg15 arg5 u6
  exact c2051 u12 u11 u3

private theorem r2924 (P : Nat → Prop)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1129 : C1129 P)
    (c1140 : C1140 P)
    (c1113 : C1113 P)
    (c1098 : C1098 P)
    (c1111 : C1111 P)
    (c36 : C36 P)
    (c30 : C30 P)
    (c16 : C16 P)
    (c1138 : C1138 P)
    (c1127 : C1127 P)
    (c1096 : C1096 P)
    (c1084 : C1084 P)
    (c748 : C748 P)
    (c1071 : C1071 P)
    (c1099 : C1099 P)
    (c557 : C557 P)
    : C2924 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : ¬ P 24 := fun opp => c47 opp arg9
  have u1 : ¬ P 22 := fun opp => c44 opp u0
  have u2 : ¬ P 21 := fun opp => c43 opp u1
  have u3 : ¬ P 20 := fun opp => c41 opp u2
  have u4 : ¬ P 359 := fun opp => c1129 opp u3 u0
  have u5 : ¬ P 355 := fun opp => c1140 opp u3 u0
  have u6 : ¬ P 363 := fun opp => c1113 opp u3 arg9
  have u7 : ¬ P 367 := fun opp => c1098 opp u3 arg9
  have u8 : ¬ P 364 := fun opp => c1111 opp u1 arg9
  have u9 : ¬ P 17 := fun opp => c36 opp arg9
  have u10 : ¬ P 14 := fun opp => c30 opp u9
  have u11 : ¬ P 8 := fun opp => c16 opp u10
  have u12 : ¬ P 356 := fun opp => c1138 opp u1 u0
  have u13 : ¬ P 360 := fun opp => c1127 opp u1 u0
  have u14 : ¬ P 368 := fun opp => c1096 opp u0 arg9
  have u15 : ¬ P 372 := fun opp => c1084 opp u0 arg9
  have u16 : ¬ P 370 := fun opp => c748 opp arg0
  have u17 : ¬ P 374 := fun opp => c1071 opp arg0 u11
  have u18 : ¬ P 366 := fun opp => c1099 opp arg0 arg9
  exact c557 u5 u12 arg8 arg2 u4 u13 arg3 arg1 u6 u8 arg7 u18 u7 u14 arg6 u16 arg5 u15 arg4 u17

theorem deriveD0 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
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
    (hB39 : B39 P)
    (hB4 : B4 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB43 : B43 P)
    (hB44 : B44 P)
    (hB45 : B45 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB5 : B5 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB57 : B57 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hB7 : B7 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    : D0 P := by
  have c2887 := r2887 P hB0.c36 hB28.c1304 hB28.c1290 hB28.c1282 hB28.c1268 hB0.c38 hB28.c1262 hB27.c1250 hB27.c1242 hB27.c1226 hB20.c940 hB20.c929 hB20.c921 hB20.c907 hB19.c900 hB19.c887 hB19.c881 hB19.c863 hB29.c1332 hB29.c1309 hB0.c35 hB29.c1335 hB29.c1311 hB21.c954 hB20.c943 hB1.c51 hB21.c956 hB20.c945 hB0.c40 hB20.c906 hB20.c927 hB19.c886 hB20.c925 hB19.c883 hB20.c904 hB28.c1267 hB28.c1289 hB27.c1249 hB28.c1287 hB27.c1246 hB28.c1265 hB14.c650 hB16.c729 hB16.c730 hB10.c495
  have c2888 := r2888 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB0.c25 hB50.c2253 hB49.c2238 hB1.c47 hB0.c44 hB3.c152 hB3.c146 hB3.c140 hB2.c134 hB2.c128 hB50.c2251 hB49.c2217 hB50.c2279 hB50.c2263 hB49.c2235 hB49.c2214 hB18.c825 hB49.c2218 hB2.c123
  have c2889 := r2889 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB35.c1603 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB35.c1602 hB17.c785 hB0.c28 hB0.c6 hB0.c5 hB0.c3 hB48.c2183 hB48.c2173 hB0.c15 hB1.c46 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB3.c159 hB3.c162 hB3.c156 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB48.c2172 hB47.c2156 hB18.c822 hB47.c2146 hB3.c154
  have c2890 := r2890 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB0.c25 hB0.c23 hB51.c2323 hB51.c2310 hB1.c47 hB0.c44 hB0.c43 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB0.c28 hB48.c2183 hB48.c2173 hB0.c15 hB1.c46 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB3.c159 hB51.c2321 hB50.c2294 hB3.c162 hB3.c156 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB0.c41 hB48.c2172 hB47.c2156 hB0.c35 hB17.c785 hB35.c1602 hB35.c1603 c2889 hB2.c92 hB47.c2145 hB48.c2161 hB3.c154
  have c2891 := r2891 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB52.c2365 hB52.c2355 hB0.c35 hB18.c834 hB50.c2282 c2888 hB1.c61 hB62.c2791
  have c2892 := r2892 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB52.c2365 hB52.c2355 hB0.c15 hB0.c35 hB50.c2295 hB51.c2296 hB62.c2804 hB1.c61
  have c2894 := r2894 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB52.c2375 hB52.c2357 hB0.c35 hB0.c15 hB1.c51 hB5.c252 hB44.c1987 hB43.c1971 hB43.c1960 hB43.c1946 hB6.c276 hB5.c270 hB5.c264 hB5.c258 hB53.c2391 hB52.c2383 hB52.c2365 hB52.c2355 hB43.c1958 hB42.c1928 hB43.c1943 hB42.c1925 hB44.c1985 hB43.c1969 hB18.c811 hB42.c1913 hB43.c1948 hB43.c1962 hB62.c2809 hB5.c247 hB60.c2744 hB63.c2874 hB1.c61
  have c2895 := r2895 P hB1.c52 hB0.c36 hB0.c30 hB0.c28 hB0.c25 hB0.c23 hB0.c20 hB37.c1669 hB36.c1643 hB1.c57 hB0.c35 hB8.c400 hB8.c394 hB8.c388 hB8.c382 hB8.c376 hB35.c1620 hB35.c1600 hB35.c1618 hB35.c1584 hB37.c1667 hB36.c1641 hB35.c1598 hB35.c1582 hB17.c783 hB34.c1568 hB35.c1604 hB36.c1625 hB8.c371
  have c2896 := r2896 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB52.c2349 hB51.c2333 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB51.c2323 hB51.c2310 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB51.c2321 hB50.c2294 hB52.c2365 hB52.c2355 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB0.c35 c2892 c2894 hB2.c92 hB18.c834 hB50.c2282 c2891 hB1.c61 hB50.c2255
  have c2897 := r2897 P hB0.c30 hB0.c16 hB0.c13 hB0.c6 hB0.c43 hB38.c1736 hB38.c1754 hB57.c2596 hB57.c2598 hB60.c2704 hB60.c2707 hB63.c2853 hB6.c309 hB9.c433 hB32.c1460
  have c2898 := r2898 P hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB50.c2281 hB50.c2265 hB50.c2253 hB49.c2238 hB3.c152 hB3.c146 hB3.c140 hB2.c134 hB2.c128 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB52.c2365 hB52.c2355 hB50.c2251 hB49.c2217 hB50.c2279 hB50.c2263 hB49.c2235 hB49.c2214 hB0.c15 hB50.c2254 hB51.c2324 hB61.c2784 hB61.c2790 c2895 hB2.c123 hB59.c2677 hB18.c827 hB1.c61
  have c2899 := r2899 P hB0.c30 hB0.c16 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB0.c28 hB0.c25 hB0.c23 hB0.c20 hB37.c1669 hB36.c1643 hB0.c35 hB8.c400 hB8.c394 hB8.c388 hB8.c382 hB8.c376 hB35.c1620 hB35.c1600 hB34.c1566 hB34.c1543 hB34.c1532 hB33.c1520 hB35.c1618 hB35.c1584 hB37.c1667 hB36.c1641 hB33.c1530 hB33.c1506 hB0.c15 hB35.c1598 hB35.c1582 hB34.c1564 hB34.c1541 hB33.c1518 hB33.c1504 hB35.c1588 hB57.c2602 hB57.c2608 hB58.c2635 hB58.c2653 hB59.c2666 hB63.c2857 hB63.c2859 hB8.c402 hB8.c371 hB34.c1545
  have c2900 := r2900 P hB0.c30 hB0.c16 hB0.c13 hB0.c6 hB38.c1736 hB38.c1754 hB60.c2704 hB60.c2707 c2897 hB6.c309 hB32.c1472
  have c2901 := r2901 P hB1.c52 c2898 c2896
  have c2902 := r2902 P hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB52.c2349 hB51.c2333 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB1.c90 hB1.c84 hB1.c78 hB1.c72 hB1.c66 hB51.c2323 hB51.c2310 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB51.c2321 hB50.c2294 hB52.c2365 hB52.c2355 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB0.c35 c2892 c2894 c2901 hB62.c2797 hB62.c2798 hB2.c92 hB18.c834 hB50.c2282 hB1.c61
  have c2903 := r2903 P hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c18 hB40.c1809 hB39.c1793 hB0.c11 hB40.c1811 hB39.c1795 hB0.c25 hB0.c23 hB0.c20 hB9.c431 hB9.c425 hB9.c419 hB9.c413 hB9.c407 hB32.c1480 hB32.c1468 hB32.c1482 hB32.c1470 hB0.c15 hB1.c47 hB0.c44 hB0.c43 hB1.c57 c2899 c2900 c2902 hB22.c1014 hB22.c1027 hB54.c2459 hB57.c2597 hB57.c2599 hB63.c2854 hB63.c2855 hB9.c433 hB16.c744 hB23.c1049 hB13.c588
  have c2904 := r2904 P hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c18 hB38.c1731 hB38.c1719 hB0.c15 hB38.c1733 hB38.c1721 hB0.c38 hB0.c13 hB0.c11 hB7.c338 hB7.c332 hB7.c326 hB7.c320 hB6.c314 hB39.c1766 hB38.c1749 hB32.c1449 hB31.c1439 hB0.c25 hB32.c1457 hB32.c1441 hB0.c23 hB32.c1459 hB32.c1451 hB39.c1780 hB38.c1753 hB39.c1784 hB39.c1771 hB31.c1428 hB31.c1411 hB0.c28 hB31.c1431 hB31.c1413 hB0.c6 hB1.c47 hB0.c44 hB23.c1046 hB0.c43 hB23.c1048 hB23.c1037 hB31.c1424 c2887 hB1.c56 hB37.c1697 hB37.c1701 hB38.c1711 hB38.c1716 hB37.c1670 hB37.c1677 hB37.c1685 hB37.c1688 hB29.c1339 hB30.c1351 hB30.c1358 hB30.c1365 hB30.c1372 hB30.c1384 hB30.c1393 hB31.c1406 hB38.c1727 c2903 hB37.c1696 hB37.c1710 hB37.c1684 hB37.c1705 hB37.c1680 hB37.c1694 hB30.c1370 hB30.c1391 hB30.c1357 hB30.c1389 hB30.c1354 hB30.c1368 hB7.c340 hB10.c464 hB31.c1415
  have c2907 := r2907 P hB29.c1332 hB29.c1309 hB0.c35 hB29.c1335 hB29.c1311 hB28.c1267 hB28.c1289 hB27.c1249 hB28.c1287 hB27.c1246 hB28.c1265 hB10.c495
  have c2911 := r2911 P hB0.c18 hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB1.c47 hB0.c44 hB23.c1068 hB23.c1058 hB0.c43 hB23.c1070 hB23.c1060 hB0.c25 hB0.c23 hB28.c1304 hB28.c1290 hB28.c1282 hB28.c1268 hB1.c54 hB13.c593 hB13.c599 hB13.c605 hB13.c611 hB13.c614 hB13.c617 hB0.c38 hB22.c1024 hB22.c1035 hB23.c1046 hB23.c1037 hB23.c1048 hB6.c314 hB7.c320 hB7.c326 hB7.c332 hB7.c338 hB38.c1753 hB39.c1780 hB32.c1451 hB32.c1459 hB32.c1441 hB32.c1457 hB31.c1439 hB32.c1449 hB9.c438 hB9.c444 hB9.c450 hB10.c456 hB10.c462 hB27.c1226 hB27.c1242 hB27.c1250 hB28.c1262 hB39.c1771 hB39.c1784 hB38.c1749 hB39.c1766 c2904 hB16.c731 hB16.c732 c2907 hB0.c40 c2903
  have c2912 := r2912 P hB32.c1480 hB32.c1468 hB0.c23 hB32.c1482 hB32.c1470 hB23.c1068 hB23.c1058 hB0.c43 hB23.c1070 hB23.c1060 hB0.c38 hB22.c1024 hB22.c1035 hB23.c1046 hB23.c1037 hB23.c1048 hB32.c1451 hB32.c1459 hB32.c1441 hB32.c1457 hB31.c1439 hB32.c1449 hB9.c433 hB16.c744 hB16.c745 hB22.c1025 hB23.c1049 hB23.c1052 hB13.c588
  have c2913 := r2913 P hB0.c18 hB40.c1809 hB39.c1793 hB0.c11 hB40.c1811 hB39.c1795 hB32.c1480 hB32.c1468 hB0.c23 hB32.c1482 hB32.c1470 hB0.c6 hB38.c1753 hB39.c1780 hB32.c1451 hB32.c1459 hB32.c1441 hB32.c1457 hB31.c1439 hB32.c1449 hB39.c1771 hB39.c1784 hB38.c1749 hB39.c1766 hB6.c309 hB9.c433 hB32.c1472
  have c2914 := r2914 P hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c8 hB42.c1910 hB42.c1892 hB6.c283 hB41.c1879 hB41.c1859 hB6.c307 hB6.c301 hB6.c295 hB6.c289 hB41.c1872 hB40.c1838 hB0.c6 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB41.c1853 hB40.c1831 hB42.c1908 hB41.c1890 hB17.c804 hB40.c1813 hB41.c1860 hB41.c1880 hB63.c2870 hB6.c278
  have c2915 := r2915 P hB1.c52 hB0.c36 hB0.c30 hB0.c25 hB0.c23 hB0.c20 hB34.c1566 hB34.c1543 hB9.c431 hB9.c425 hB9.c419 hB9.c413 hB9.c407 hB34.c1532 hB33.c1520 hB33.c1530 hB33.c1506 hB34.c1564 hB34.c1541 hB33.c1518 hB33.c1504 hB33.c1521 hB34.c1533 hB8.c402 hB17.c779
  have c2916 := r2916 P c2914 c2888
  have c2917 := r2917 P hB48.c2200 hB49.c2219 hB61.c2788 hB2.c123
  have c2918 := r2918 P hB1.c52 hB0.c36 hB0.c35 hB0.c30 hB0.c16 hB0.c15 hB0.c13 hB0.c11 hB1.c51 hB0.c8 hB5.c252 hB44.c1987 hB43.c1971 hB43.c1960 hB43.c1946 hB6.c276 hB5.c270 hB5.c264 hB5.c258 hB0.c28 hB0.c25 hB0.c23 hB0.c20 hB37.c1669 hB36.c1643 hB1.c57 hB8.c400 hB8.c394 hB8.c388 hB8.c382 hB8.c376 hB35.c1620 hB35.c1600 hB43.c1958 hB42.c1928 hB0.c6 hB0.c5 hB35.c1618 hB35.c1584 hB43.c1943 hB42.c1925 hB44.c1985 hB43.c1969 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB37.c1667 hB36.c1641 hB35.c1598 hB35.c1582 hB18.c811 hB35.c1587 hB36.c1624 hB42.c1913 hB43.c1948 hB43.c1962 hB58.c2652 hB8.c371 hB5.c247 hB36.c1646
  have c2919 := r2919 P hB0.c39 hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB0.c25 hB0.c23 hB51.c2323 hB51.c2310 hB50.c2281 hB50.c2265 hB1.c47 hB0.c44 hB0.c43 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB50.c2253 hB49.c2238 hB3.c152 hB3.c146 hB3.c140 hB2.c134 hB2.c128 hB51.c2321 hB50.c2294 hB0.c20 hB34.c1566 hB34.c1543 hB9.c431 hB9.c425 hB9.c419 hB9.c413 hB9.c407 hB34.c1532 hB33.c1520 hB52.c2347 hB51.c2331 hB50.c2251 hB49.c2217 hB51.c2308 hB50.c2292 hB50.c2279 hB50.c2263 hB33.c1530 hB33.c1506 hB49.c2235 hB49.c2214 hB0.c15 hB34.c1564 hB34.c1541 hB33.c1518 hB33.c1504 hB0.c35 hB33.c1486 hB34.c1571 hB50.c2268 c2915 c2916 c2917 c2918 hB2.c92 hB33.c1508 hB58.c2612 hB58.c2616 hB8.c402
  have c2920 := r2920 P hB0.c39 hB0.c25 hB0.c23 hB0.c20 hB34.c1566 hB34.c1543 hB34.c1564 hB34.c1541 hB33.c1508 hB58.c2612 hB58.c2616 hB8.c402
  have c2921 := r2921 P hB1.c52 hB0.c36 hB0.c30 hB0.c16 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB52.c2349 hB51.c2333 hB0.c25 hB0.c23 hB51.c2323 hB51.c2310 hB1.c47 hB0.c44 hB0.c43 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB51.c2321 hB50.c2294 hB45.c2058 hB45.c2048 hB45.c2059 hB45.c2049 hB0.c20 hB9.c431 hB9.c425 hB9.c419 hB9.c413 hB9.c407 hB34.c1532 hB33.c1520 hB52.c2347 hB51.c2331 hB51.c2308 hB50.c2292 hB33.c1530 hB33.c1506 hB0.c28 hB33.c1518 hB33.c1504 hB0.c35 c2919 c2902 hB32.c1485 hB49.c2240 hB51.c2311 hB62.c2803 c2915 c2920 hB2.c92 hB44.c1989 hB44.c2010 hB61.c2750 hB61.c2753 c2888 hB4.c216 hB45.c2051
  have c2922 := r2922 P hB34.c1567 hB35.c1585 hB58.c2650 hB59.c2664 hB8.c371
  have c2923 := r2923 P hB0.c36 hB0.c30 hB0.c25 hB0.c23 hB0.c16 hB0.c13 hB44.c1989 hB44.c2010 hB61.c2750 hB61.c2753 c2914 c2888 hB4.c216 hB45.c2051
  have c2924 := r2924 P hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB25.c1129 hB25.c1140 hB24.c1113 hB24.c1098 hB24.c1111 hB0.c36 hB0.c30 hB0.c16 hB25.c1138 hB25.c1127 hB24.c1096 hB24.c1084 hB16.c748 hB23.c1071 hB24.c1099 hB12.c557
  exact ⟨c2887, c2888, c2889, c2890, c2891, c2892, c2894, c2895, c2896, c2897, c2898, c2899, c2900, c2901, c2902, c2903, c2904, c2907, c2911, c2912, c2913, c2914, c2915, c2916, c2917, c2918, c2919, c2920, c2921, c2922, c2923, c2924⟩
end E827Upper.Ordinary.RUP
