module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r2965 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2944 : C2944 P)
    (c717 : C717 P)
    (c714 : C714 P)
    : C2965 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : ¬ P 9 := fun opp => c717 arg2 arg3 arg4 arg16 arg6 arg7 arg0 arg9 arg15 opp arg10 arg11 arg12 arg13 arg14 arg20 arg24 arg17 arg18 arg19 arg23 arg21 arg22 arg5 arg1 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg8 u0 u1
  exact c714 arg2 arg3 arg4 arg16 arg6 arg7 arg0 arg9 arg15 u2 arg10 arg11 arg12 arg13 arg14 arg20 arg24 arg17 arg18 arg19 arg23 arg21 arg22 arg5 arg1 arg25 arg26 arg27 arg28 arg29 arg30 arg31 arg8 u0 u1

private theorem r2968 (P : Nat → Prop)
    (c16 : C16 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c25 : C25 P)
    (c32 : C32 P)
    (c7 : C7 P)
    (c1974 : C1974 P)
    (c2 : C2 P)
    (c1 : C1 P)
    (c2338 : C2338 P)
    (c2337 : C2337 P)
    (c9 : C9 P)
    (c2953 : C2953 P)
    (c2960 : C2960 P)
    (c1949 : C1949 P)
    (c1954 : C1954 P)
    (c1966 : C1966 P)
    (c14 : C14 P)
    (c1915 : C1915 P)
    (c1922 : C1922 P)
    (c1933 : C1933 P)
    (c1938 : C1938 P)
    (c1963 : C1963 P)
    (c2192 : C2192 P)
    (c2194 : C2194 P)
    (c2773 : C2773 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2191 : C2191 P)
    (c2199 : C2199 P)
    (c2963 : C2963 P)
    (c42 : C42 P)
    (c50 : C50 P)
    (c1979 : C1979 P)
    (c2961 : C2961 P)
    (c41 : C41 P)
    (c36 : C36 P)
    (c53 : C53 P)
    (c55 : C55 P)
    (c37 : C37 P)
    (c39 : C39 P)
    (c2946 : C2946 P)
    (c58 : C58 P)
    (c44 : C44 P)
    (c2965 : C2965 P)
    : C2968 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : ¬ P 8 := fun opp => c16 opp arg1
  have u1 : ¬ P 6 := fun opp => c13 opp u0
  have u2 : ¬ P 3 := fun opp => c6 opp u1
  have u3 : ¬ P 12 := fun opp => c25 opp arg1
  have u4 : P 25 := Classical.byContradiction fun opp => c32 arg2 opp
  have u5 : ¬ P 4 := fun opp => c7 opp arg4
  have u6 : ¬ P 158 := fun opp => c1974 opp arg5 arg4
  have u7 : ¬ P 1 := fun opp => c2 opp u5
  have u8 : ¬ P 0 := fun opp => c1 opp u7
  have u9 : ¬ P 2 := fun opp => c2338 arg5 opp u8
  have u10 : ¬ P 11 := fun opp => c2337 arg5 opp u9
  have u11 : ¬ P 5 := fun opp => c9 opp u10
  have u12 : P 17 := Classical.byContradiction fun opp => c2953 opp arg5
  have u13 : P 26 := Classical.byContradiction fun opp => c2960 opp u12
  have u14 : ¬ P 166 := fun opp => c1949 opp u13 u11
  have u15 : ¬ P 165 := fun opp => c1954 opp u13 u11
  have u16 : ¬ P 161 := fun opp => c1966 opp u13 u11
  have u17 : ¬ P 7 := fun opp => c14 opp arg3
  have u18 : ¬ P 174 := fun opp => c1915 opp u13 u17
  have u19 : ¬ P 173 := fun opp => c1922 opp u13 u17
  have u20 : ¬ P 170 := fun opp => c1933 opp u13 u17
  have u21 : ¬ P 169 := fun opp => c1938 opp u13 u17
  have u22 : ¬ P 162 := fun opp => c1963 opp u13 u11
  have u23 : ¬ P 98 := fun opp => c2192 opp arg5 arg4
  have u24 : ¬ P 97 := fun opp => c2194 opp arg5 arg4
  have u25 : ¬ P 102 := fun opp => c2773 opp arg5 u7 arg4
  have u26 : ¬ P 112 := fun opp => c2156 opp u17 arg3
  have u27 : ¬ P 108 := fun opp => c2172 opp u17 arg3
  have u28 : ¬ P 107 := fun opp => c2173 opp u7 arg3
  have u29 : ¬ P 103 := fun opp => c2183 opp u7 arg3
  have u30 : ¬ P 111 := fun opp => c2159 opp u9 arg3
  have u31 : ¬ P 104 := fun opp => c2182 opp u9 arg3
  have u32 : ¬ P 99 := fun opp => c2191 opp u7 u17
  have u33 : ¬ P 95 := fun opp => c2199 opp u7 u17
  have u34 : ¬ P 23 := fun opp => c2963 opp u33 u32 u31 u30 u29 u28 u27 u26 u17 u9 u25 u24 u23
  have u35 : ¬ P 21 := fun opp => c42 opp u34
  have u36 : P 30 := Classical.byContradiction fun opp => c50 u13 opp
  have u37 : ¬ P 157 := fun opp => c1979 opp u36 u35
  have u38 : P 16 := Classical.byContradiction fun opp => c2961 opp u37 u22 u21 u20 u19 u18 u17 u16 u15 u14 u11 u6 u5
  have u39 : ¬ P 20 := fun opp => c41 opp u35
  have u40 : P 27 := Classical.byContradiction fun opp => c36 u12 opp
  have u41 : P 28 := Classical.byContradiction fun opp => c53 u40 opp
  have u42 : P 29 := Classical.byContradiction fun opp => c55 u41 opp
  have u43 : P 18 := Classical.byContradiction fun opp => c37 u12 opp
  have u44 : P 19 := Classical.byContradiction fun opp => c39 u43 opp
  have u45 : P 31 := Classical.byContradiction fun opp => c2946 opp arg5
  have u46 : P 32 := Classical.byContradiction fun opp => c58 u45 opp
  have u47 : ¬ P 22 := fun opp => c44 opp arg0
  exact c2965 u1 arg0 u8 u7 u9 u34 u5 u11 u46 u17 arg4 u10 u3 arg3 arg1 u0 u2 u12 u43 u44 arg2 u35 u47 u39 u38 u4 u13 u40 u41 u42 u36 u45

private theorem r2969 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2943 : C2943 P)
    (c2192 : C2192 P)
    (c2194 : C2194 P)
    (c7 : C7 P)
    (c2 : C2 P)
    (c2773 : C2773 P)
    (c1 : C1 P)
    (c2338 : C2338 P)
    (c14 : C14 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2191 : C2191 P)
    (c2199 : C2199 P)
    (c2963 : C2963 P)
    (c32 : C32 P)
    (c982 : C982 P)
    (c1974 : C1974 P)
    (c2337 : C2337 P)
    (c9 : C9 P)
    (c2953 : C2953 P)
    (c2960 : C2960 P)
    (c1949 : C1949 P)
    (c1954 : C1954 P)
    (c1966 : C1966 P)
    (c1915 : C1915 P)
    (c1922 : C1922 P)
    (c1933 : C1933 P)
    (c1938 : C1938 P)
    (c1963 : C1963 P)
    (c42 : C42 P)
    (c50 : C50 P)
    (c1979 : C1979 P)
    (c2961 : C2961 P)
    (c959 : C959 P)
    (c41 : C41 P)
    (c36 : C36 P)
    (c53 : C53 P)
    (c55 : C55 P)
    (c37 : C37 P)
    (c39 : C39 P)
    (c2946 : C2946 P)
    (c58 : C58 P)
    (c16 : C16 P)
    (c25 : C25 P)
    (c13 : C13 P)
    (c2214 : C2214 P)
    (c2235 : C2235 P)
    (c2238 : C2238 P)
    (c2253 : C2253 P)
    (c6 : C6 P)
    (c2263 : C2263 P)
    (c2279 : C2279 P)
    (c2265 : C2265 P)
    (c2281 : C2281 P)
    (c2217 : C2217 P)
    (c2251 : C2251 P)
    (c2968 : C2968 P)
    (c2964 : C2964 P)
    (c2275 : C2275 P)
    (c2435 : C2435 P)
    (c2267 : C2267 P)
    (c715 : C715 P)
    (c2203 : C2203 P)
    (c2211 : C2211 P)
    (c2222 : C2222 P)
    (c2228 : C2228 P)
    (c2241 : C2241 P)
    (c2245 : C2245 P)
    (c2256 : C2256 P)
    (c2260 : C2260 P)
    (c123 : C123 P)
    : C2969 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : ¬ P 98 := fun opp => c2192 opp arg4 arg3
  have u3 : ¬ P 97 := fun opp => c2194 opp arg4 arg3
  have u4 : ¬ P 4 := fun opp => c7 opp arg3
  have u5 : ¬ P 1 := fun opp => c2 opp u4
  have u6 : ¬ P 102 := fun opp => c2773 opp arg4 u5 arg3
  have u7 : ¬ P 0 := fun opp => c1 opp u5
  have u8 : ¬ P 2 := fun opp => c2338 arg4 opp u7
  have u9 : ¬ P 7 := fun opp => c14 opp arg2
  have u10 : ¬ P 112 := fun opp => c2156 opp u9 arg2
  have u11 : ¬ P 108 := fun opp => c2172 opp u9 arg2
  have u12 : ¬ P 107 := fun opp => c2173 opp u5 arg2
  have u13 : ¬ P 103 := fun opp => c2183 opp u5 arg2
  have u14 : ¬ P 111 := fun opp => c2159 opp u8 arg2
  have u15 : ¬ P 104 := fun opp => c2182 opp u8 arg2
  have u16 : ¬ P 99 := fun opp => c2191 opp u5 u9
  have u17 : ¬ P 95 := fun opp => c2199 opp u5 u9
  have u18 : ¬ P 23 := fun opp => c2963 opp u17 u16 u15 u14 u13 u12 u11 u10 u9 u8 u6 u3 u2
  have u19 : P 25 := Classical.byContradiction fun opp => c32 arg1 opp
  have u20 : ¬ P 409 := fun opp => c982 opp u19 u18
  have u21 : ¬ P 158 := fun opp => c1974 opp arg4 arg3
  have u22 : ¬ P 11 := fun opp => c2337 arg4 opp u8
  have u23 : ¬ P 5 := fun opp => c9 opp u22
  have u24 : P 17 := Classical.byContradiction fun opp => c2953 opp arg4
  have u25 : P 26 := Classical.byContradiction fun opp => c2960 opp u24
  have u26 : ¬ P 166 := fun opp => c1949 opp u25 u23
  have u27 : ¬ P 165 := fun opp => c1954 opp u25 u23
  have u28 : ¬ P 161 := fun opp => c1966 opp u25 u23
  have u29 : ¬ P 174 := fun opp => c1915 opp u25 u9
  have u30 : ¬ P 173 := fun opp => c1922 opp u25 u9
  have u31 : ¬ P 170 := fun opp => c1933 opp u25 u9
  have u32 : ¬ P 169 := fun opp => c1938 opp u25 u9
  have u33 : ¬ P 162 := fun opp => c1963 opp u25 u23
  have u34 : ¬ P 21 := fun opp => c42 opp u18
  have u35 : P 30 := Classical.byContradiction fun opp => c50 u25 opp
  have u36 : ¬ P 157 := fun opp => c1979 opp u35 u34
  have u37 : P 16 := Classical.byContradiction fun opp => c2961 opp u36 u33 u32 u31 u30 u29 u9 u28 u27 u26 u23 u21 u4
  have u38 : ¬ P 414 := fun opp => c959 opp u35 u34
  have u39 : ¬ P 20 := fun opp => c41 opp u34
  have u40 : P 27 := Classical.byContradiction fun opp => c36 u24 opp
  have u41 : P 28 := Classical.byContradiction fun opp => c53 u40 opp
  have u42 : P 29 := Classical.byContradiction fun opp => c55 u41 opp
  have u43 : P 18 := Classical.byContradiction fun opp => c37 u24 opp
  have u44 : P 19 := Classical.byContradiction fun opp => c39 u43 opp
  have u45 : P 31 := Classical.byContradiction fun opp => c2946 opp arg4
  have u46 : P 32 := Classical.byContradiction fun opp => c58 u45 opp
  have u47 : ¬ P 8 := fun opp => c16 opp arg0
  have u48 : ¬ P 12 := fun opp => c25 opp arg0
  have u49 : ¬ P 6 := fun opp => c13 opp u47
  have u50 : ¬ P 92 := fun opp => c2214 opp u49 u48
  have u51 : ¬ P 88 := fun opp => c2235 opp u49 u48
  have u52 : ¬ P 87 := fun opp => c2238 opp u7 u48
  have u53 : ¬ P 83 := fun opp => c2253 opp u7 u48
  have u54 : ¬ P 3 := fun opp => c6 opp u49
  have u55 : ¬ P 80 := fun opp => c2263 opp u54 u49
  have u56 : ¬ P 76 := fun opp => c2279 opp u54 u49
  have u57 : ¬ P 79 := fun opp => c2265 opp u7 u49
  have u58 : ¬ P 75 := fun opp => c2281 opp u7 u49
  have u59 : ¬ P 91 := fun opp => c2217 opp u54 u48
  have u60 : ¬ P 84 := fun opp => c2251 opp u54 u48
  have u61 : P 24 := Classical.byContradiction fun opp => c2968 opp arg0 arg1 arg2 arg3 arg4
  have u62 : P 413 := Classical.byContradiction fun opp => c2964 u61 u19 opp u20 u38 u18 u42
  have u63 : ¬ P 77 := fun opp => c2275 opp u61 u39
  have u64 : ¬ P 9 := fun opp => c2435 u62 opp u54 arg0
  have u65 : ¬ P 78 := fun opp => c2267 opp arg4 u64
  have u66 : P 22 := Classical.byContradiction fun opp => c715 u7 u5 u8 u54 u4 u23 u49 u9 u47 u64 arg3 u22 u48 arg2 arg0 arg1 u37 u24 u43 u44 u39 u34 opp u18 u61 u19 u25 u40 u41 u42 u35 u45 u46 u1 u0
  have u67 : ¬ P 94 := fun opp => c2203 opp u66 u49
  have u68 : ¬ P 93 := fun opp => c2211 opp u66 u49
  have u69 : ¬ P 90 := fun opp => c2222 opp u66 u49
  have u70 : ¬ P 89 := fun opp => c2228 opp u66 u49
  have u71 : ¬ P 86 := fun opp => c2241 opp u66 u54
  have u72 : ¬ P 85 := fun opp => c2245 opp u66 u54
  have u73 : ¬ P 82 := fun opp => c2256 opp u66 u54
  have u74 : ¬ P 81 := fun opp => c2260 opp u66 u54
  exact c123 u58 u56 u63 u65 u57 u55 u74 u73 u53 u60 u72 u71 u52 u51 u70 u69 u59 u50 u68 u67

private theorem r2970 (P : Nat → Prop)
    (c965 : C965 P)
    (c966 : C966 P)
    : C2970 P := by
  intro arg0 arg1
  have u0 : ¬ P 9 := fun opp => c965 arg1 arg0 opp
  exact c966 arg1 arg0 u0

private theorem r2971 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2953 : C2953 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c2192 : C2192 P)
    (c2194 : C2194 P)
    (c7 : C7 P)
    (c2 : C2 P)
    (c2773 : C2773 P)
    (c1 : C1 P)
    (c2338 : C2338 P)
    (c14 : C14 P)
    (c2156 : C2156 P)
    (c2172 : C2172 P)
    (c2173 : C2173 P)
    (c2183 : C2183 P)
    (c2159 : C2159 P)
    (c2182 : C2182 P)
    (c2191 : C2191 P)
    (c2199 : C2199 P)
    (c2963 : C2963 P)
    (c42 : C42 P)
    (c959 : C959 P)
    (c37 : C37 P)
    (c39 : C39 P)
    (c1385 : C1385 P)
    (c1373 : C1373 P)
    (c2337 : C2337 P)
    (c1340 : C1340 P)
    (c36 : C36 P)
    (c53 : C53 P)
    (c55 : C55 P)
    (c32 : C32 P)
    (c1355 : C1355 P)
    (c1369 : C1369 P)
    (c1359 : C1359 P)
    (c1366 : C1366 P)
    (c1367 : C1367 P)
    (c1394 : C1394 P)
    (c1407 : C1407 P)
    (c1416 : C1416 P)
    (c1425 : C1425 P)
    (c982 : C982 P)
    (c2969 : C2969 P)
    (c29 : C29 P)
    (c1388 : C1388 P)
    (c1410 : C1410 P)
    (c1427 : C1427 P)
    (c1352 : C1352 P)
    (c1390 : C1390 P)
    (c1412 : C1412 P)
    (c1430 : C1430 P)
    (c2964 : C2964 P)
    (c464 : C464 P)
    (c2970 : C2970 P)
    : C2971 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 17 := Classical.byContradiction fun opp => c2953 opp arg3
  have u2 : P 26 := Classical.byContradiction fun opp => c2960 opp u1
  have u3 : P 30 := Classical.byContradiction fun opp => c50 u2 opp
  have u4 : ¬ P 98 := fun opp => c2192 opp arg3 arg2
  have u5 : ¬ P 97 := fun opp => c2194 opp arg3 arg2
  have u6 : ¬ P 4 := fun opp => c7 opp arg2
  have u7 : ¬ P 1 := fun opp => c2 opp u6
  have u8 : ¬ P 102 := fun opp => c2773 opp arg3 u7 arg2
  have u9 : ¬ P 0 := fun opp => c1 opp u7
  have u10 : ¬ P 2 := fun opp => c2338 arg3 opp u9
  have u11 : ¬ P 7 := fun opp => c14 opp arg1
  have u12 : ¬ P 112 := fun opp => c2156 opp u11 arg1
  have u13 : ¬ P 108 := fun opp => c2172 opp u11 arg1
  have u14 : ¬ P 107 := fun opp => c2173 opp u7 arg1
  have u15 : ¬ P 103 := fun opp => c2183 opp u7 arg1
  have u16 : ¬ P 111 := fun opp => c2159 opp u10 arg1
  have u17 : ¬ P 104 := fun opp => c2182 opp u10 arg1
  have u18 : ¬ P 99 := fun opp => c2191 opp u7 u11
  have u19 : ¬ P 95 := fun opp => c2199 opp u7 u11
  have u20 : ¬ P 23 := fun opp => c2963 opp u19 u18 u17 u16 u15 u14 u13 u12 u11 u10 u8 u5 u4
  have u21 : ¬ P 21 := fun opp => c42 opp u20
  have u22 : ¬ P 414 := fun opp => c959 opp u3 u21
  have u23 : P 18 := Classical.byContradiction fun opp => c37 u1 opp
  have u24 : P 19 := Classical.byContradiction fun opp => c39 u23 opp
  have u25 : ¬ P 305 := fun opp => c1385 opp u24 arg1
  have u26 : ¬ P 306 := fun opp => c1373 opp u24 arg1
  have u27 : ¬ P 11 := fun opp => c2337 arg3 opp u10
  have u28 : ¬ P 314 := fun opp => c1340 opp u3 u27
  have u29 : P 27 := Classical.byContradiction fun opp => c36 u1 opp
  have u30 : P 28 := Classical.byContradiction fun opp => c53 u29 opp
  have u31 : P 29 := Classical.byContradiction fun opp => c55 u30 opp
  have u32 : P 25 := Classical.byContradiction fun opp => c32 arg0 opp
  have u33 : ¬ P 311 := fun opp => c1355 opp u24 arg0
  have u34 : ¬ P 307 := fun opp => c1369 opp u24 arg0
  have u35 : ¬ P 310 := fun opp => c1359 opp arg0 arg1
  have u36 : ¬ P 309 := fun opp => c1366 opp arg0 arg1
  have u37 : ¬ P 308 := fun opp => c1367 opp arg0 arg1
  have u38 : ¬ P 302 := fun opp => c1394 opp arg0 arg1
  have u39 : ¬ P 301 := fun opp => c1407 opp arg0 arg1
  have u40 : ¬ P 298 := fun opp => c1416 opp arg0 arg1
  have u41 : ¬ P 297 := fun opp => c1425 opp arg0 arg1
  have u42 : ¬ P 409 := fun opp => c982 opp u32 u20
  have u43 : P 14 := Classical.byContradiction fun opp => c2969 opp arg0 arg1 arg2 arg3
  have u44 : P 24 := Classical.byContradiction fun opp => c29 u43 opp
  have u45 : ¬ P 304 := fun opp => c1388 opp u43 arg1
  have u46 : ¬ P 300 := fun opp => c1410 opp u43 arg1
  have u47 : ¬ P 296 := fun opp => c1427 opp u43 arg1
  have u48 : ¬ P 312 := fun opp => c1352 opp u0 u43
  have u49 : ¬ P 303 := fun opp => c1390 opp u24 u43
  have u50 : ¬ P 299 := fun opp => c1412 opp arg0 u43
  have u51 : ¬ P 295 := fun opp => c1430 opp arg0 u43
  have u52 : P 413 := Classical.byContradiction fun opp => c2964 u44 u32 opp u42 u22 u20 u31
  have u53 : P 313 := Classical.byContradiction fun opp => c464 u51 u47 u41 u40 u50 u46 u39 u38 u49 u45 u25 u26 u34 u37 u36 u35 u33 u48 opp u28
  exact c2970 u53 u52

private theorem r2972 (P : Nat → Prop)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c2143 : C2143 P)
    (c2127 : C2127 P)
    (c31 : C31 P)
    (c2117 : C2117 P)
    (c2100 : C2100 P)
    (c2059 : C2059 P)
    (c2049 : C2049 P)
    (c2041 : C2041 P)
    (c2030 : C2030 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2037 : C2037 P)
    (c2008 : C2008 P)
    (c2113 : C2113 P)
    (c2081 : C2081 P)
    (c2095 : C2095 P)
    (c2075 : C2075 P)
    (c28 : C28 P)
    (c2023 : C2023 P)
    (c2004 : C2004 P)
    (c48 : C48 P)
    (c2084 : C2084 P)
    (c2104 : C2104 P)
    (c2120 : C2120 P)
    (c2013 : C2013 P)
    (c2017 : C2017 P)
    (c1992 : C1992 P)
    (c1996 : C1996 P)
    (c2031 : C2031 P)
    (c2033 : C2033 P)
    (c2043 : C2043 P)
    (c2046 : C2046 P)
    (c2954 : C2954 P)
    (c216 : C216 P)
    (c2050 : C2050 P)
    : C2972 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 9 := fun opp => c18 opp arg3
  have u1 : ¬ P 8 := fun opp => c17 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : ¬ P 2 := fun opp => c5 opp u3
  have u5 : ¬ P 1 := fun opp => c3 opp u4
  have u6 : ¬ P 115 := fun opp => c2143 opp u5 u1
  have u7 : ¬ P 119 := fun opp => c2127 opp u5 u1
  have u8 : ¬ P 14 := fun opp => c31 opp arg3
  have u9 : ¬ P 123 := fun opp => c2117 opp u5 u8
  have u10 : ¬ P 127 := fun opp => c2100 opp u5 u8
  have u11 : ¬ P 135 := fun opp => c2059 opp u4 u0
  have u12 : ¬ P 139 := fun opp => c2049 opp u4 u0
  have u13 : ¬ P 143 := fun opp => c2041 opp u4 arg3
  have u14 : ¬ P 147 := fun opp => c2030 opp u4 arg3
  have u15 : ¬ P 136 := fun opp => c2058 opp u3 u0
  have u16 : ¬ P 140 := fun opp => c2048 opp u3 u0
  have u17 : ¬ P 144 := fun opp => c2037 opp u3 arg3
  have u18 : ¬ P 151 := fun opp => c2008 opp u3 arg3
  have u19 : ¬ P 124 := fun opp => c2113 opp u3 u8
  have u20 : ¬ P 131 := fun opp => c2081 opp u3 u8
  have u21 : ¬ P 128 := fun opp => c2095 opp u1 u8
  have u22 : ¬ P 132 := fun opp => c2075 opp u1 u8
  have u23 : ¬ P 13 := fun opp => c28 opp u8
  have u24 : ¬ P 148 := fun opp => c2023 opp u0 arg3
  have u25 : ¬ P 152 := fun opp => c2004 opp u0 arg3
  have u26 : P 25 := Classical.byContradiction fun opp => c48 arg0 opp
  have u27 : ¬ P 130 := fun opp => c2084 opp arg0 u1
  have u28 : ¬ P 126 := fun opp => c2104 opp arg0 u3
  have u29 : ¬ P 122 := fun opp => c2120 opp arg0 u3
  have u30 : ¬ P 150 := fun opp => c2013 opp u26 u0
  have u31 : ¬ P 149 := fun opp => c2017 opp u26 u0
  have u32 : ¬ P 154 := fun opp => c1992 opp u26 u0
  have u33 : ¬ P 153 := fun opp => c1996 opp u26 u0
  have u34 : ¬ P 146 := fun opp => c2031 opp u26 u3
  have u35 : ¬ P 145 := fun opp => c2033 opp u26 u3
  have u36 : ¬ P 142 := fun opp => c2043 opp u26 u3
  have u37 : ¬ P 141 := fun opp => c2046 opp u26 u3
  have u38 : P 118 := Classical.byContradiction fun opp => c2954 arg0 u6 u7 u29 u19 u20 u9 u10 u28 u21 u22 u1 arg2 u3 opp u27
  have u39 : P 138 := Classical.byContradiction fun opp => c216 u11 u15 arg1 opp u12 u16 u37 u36 u13 u17 u35 u34 u14 u24 u31 u30 u18 u25 u33 u32
  exact c2050 u39 u38 u23

private theorem r2973 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2944 : C2944 P)
    (c712 : C712 P)
    (c713 : C713 P)
    : C2973 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30 arg31
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 25 := Classical.byContradiction fun opp => c712 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg24 arg20 arg17 arg18 arg19 arg22 arg21 arg0 arg23 arg25 opp arg26 arg27 arg28 arg29 arg30 arg31 arg1 u0 u1
  exact c713 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg24 arg20 arg17 arg18 arg19 arg22 arg21 arg0 arg23 arg25 u2 arg26 arg27 arg28 arg29 arg30 arg31 arg1 u0 u1

private theorem r2976 (P : Nat → Prop)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c15 : C15 P)
    (c2960 : C2960 P)
    (c2745 : C2745 P)
    (c2747 : C2747 P)
    (c1915 : C1915 P)
    (c1922 : C1922 P)
    (c1933 : C1933 P)
    (c1938 : C1938 P)
    (c1949 : C1949 P)
    (c1954 : C1954 P)
    (c1966 : C1966 P)
    (c2961 : C2961 P)
    : C2976 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8 := fun opp => c17 opp arg3
  have u1 : ¬ P 6 := fun opp => c13 opp u0
  have u2 : ¬ P 5 := fun opp => c11 opp u1
  have u3 : ¬ P 4 := fun opp => c8 opp u2
  have u4 : ¬ P 7 := fun opp => c15 opp u0
  have u5 : P 26 := Classical.byContradiction fun opp => c2960 opp arg0
  have u6 : ¬ P 158 := fun opp => c2745 opp arg0 u1 arg3
  have u7 : ¬ P 157 := fun opp => c2747 opp arg0 u1 arg3
  have u8 : ¬ P 174 := fun opp => c1915 opp u5 u4
  have u9 : ¬ P 173 := fun opp => c1922 opp u5 u4
  have u10 : ¬ P 170 := fun opp => c1933 opp u5 u4
  have u11 : ¬ P 169 := fun opp => c1938 opp u5 u4
  have u12 : ¬ P 166 := fun opp => c1949 opp u5 u2
  have u13 : ¬ P 165 := fun opp => c1954 opp u5 u2
  have u14 : ¬ P 161 := fun opp => c1966 opp u5 u2
  exact c2961 arg1 u7 arg2 u11 u10 u9 u8 u4 u14 u13 u12 u2 u6 u3

private theorem r2977 (P : Nat → Prop)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c6 : C6 P)
    (c2927 : C2927 P)
    (c1549 : C1549 P)
    (c1558 : C1558 P)
    (c2932 : C2932 P)
    : C2977 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11
  have u0 : ¬ P 9 := fun opp => c18 opp arg11
  have u1 : ¬ P 8 := fun opp => c17 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 5 := fun opp => c11 opp u2
  have u4 : ¬ P 4 := fun opp => c8 opp u3
  have u5 : ¬ P 14 := fun opp => c31 opp arg11
  have u6 : ¬ P 12 := fun opp => c25 opp u5
  have u7 : ¬ P 11 := fun opp => c23 opp u6
  have u8 : ¬ P 10 := fun opp => c20 opp u7
  have u9 : ¬ P 3 := fun opp => c6 opp u2
  have u10 : P 178 := Classical.byContradiction fun opp => c2927 arg0 arg6 arg7 arg8 arg9 u1 arg1 opp arg2 arg3 arg4 arg5 u2 u4
  have u11 : ¬ P 258 := fun opp => c1549 opp u10 u9
  have u12 : ¬ P 257 := fun opp => c1558 opp u10 u9
  exact c2932 arg0 u11 u8 u12 arg10

private theorem r2978 (P : Nat → Prop)
    (c2973 : C2973 P)
    (c50 : C50 P)
    : C2978 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg26 arg27 arg28 arg29 arg30
  have u0 : ¬ P 30 := fun opp => c2973 arg26 arg27 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg0 arg19 arg20 arg21 arg22 arg23 arg24 arg25 arg18 arg30 arg28 arg29 opp arg1
  exact c50 arg18 u0

private theorem r2979 (P : Nat → Prop)
    (c55 : C55 P)
    (c54 : C54 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c46 : C46 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c15 : C15 P)
    (c28 : C28 P)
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
    (c2977 : C2977 P)
    (c37 : C37 P)
    (c2960 : C2960 P)
    (c2976 : C2976 P)
    (c39 : C39 P)
    (c2978 : C2978 P)
    : C2979 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 29 := Classical.byContradiction fun opp => c55 arg1 opp
  have u1 : P 32 := Classical.byContradiction fun opp => c54 arg1 opp
  have u2 : ¬ P 22 := fun opp => c44 opp arg2
  have u3 : ¬ P 21 := fun opp => c43 opp u2
  have u4 : ¬ P 20 := fun opp => c41 opp u3
  have u5 : ¬ P 23 := fun opp => c46 opp arg2
  have u6 : ¬ P 9 := fun opp => c18 opp arg3
  have u7 : ¬ P 8 := fun opp => c17 opp u6
  have u8 : ¬ P 6 := fun opp => c13 opp u7
  have u9 : ¬ P 3 := fun opp => c6 opp u8
  have u10 : ¬ P 2 := fun opp => c5 opp u9
  have u11 : ¬ P 1 := fun opp => c3 opp u10
  have u12 : ¬ P 0 := fun opp => c1 opp u11
  have u13 : ¬ P 5 := fun opp => c11 opp u8
  have u14 : ¬ P 4 := fun opp => c8 opp u13
  have u15 : ¬ P 14 := fun opp => c31 opp arg3
  have u16 : ¬ P 12 := fun opp => c25 opp u15
  have u17 : ¬ P 11 := fun opp => c23 opp u16
  have u18 : ¬ P 10 := fun opp => c20 opp u17
  have u19 : ¬ P 7 := fun opp => c15 opp u7
  have u20 : ¬ P 13 := fun opp => c28 opp u15
  have u21 : P 31 := Classical.byContradiction fun opp => c52 arg0 opp
  have u22 : ¬ P 162 := fun opp => c2739 opp arg0 u8 u6
  have u23 : ¬ P 194 := fun opp => c1816 opp arg0 u7
  have u24 : ¬ P 193 := fun opp => c1826 opp arg0 u7
  have u25 : ¬ P 190 := fun opp => c1841 opp arg0 u7
  have u26 : ¬ P 189 := fun opp => c1846 opp arg0 u7
  have u27 : ¬ P 186 := fun opp => c1861 opp arg0 u8
  have u28 : ¬ P 185 := fun opp => c1865 opp arg0 u8
  have u29 : ¬ P 182 := fun opp => c1882 opp arg0 u8
  have u30 : ¬ P 181 := fun opp => c1886 opp arg0 u8
  have u31 : ¬ P 177 := fun opp => c1903 opp u21 u2
  have u32 : P 17 := Classical.byContradiction fun opp => c2977 opp u31 u30 u29 u28 u27 u26 u25 u24 u23 u21 arg3
  have u33 : P 18 := Classical.byContradiction fun opp => c37 u32 opp
  have u34 : P 26 := Classical.byContradiction fun opp => c2960 opp u32
  have u35 : P 16 := Classical.byContradiction fun opp => c2976 u32 opp u22 u6
  have u36 : P 19 := Classical.byContradiction fun opp => c39 u33 opp
  exact c2978 u33 u21 u12 u11 u10 u9 u14 u13 u8 u19 u7 u6 u18 u17 u16 u20 u15 u32 u34 u36 u35 u3 u4 u5 arg3 arg2 u2 u1 arg1 u0 arg0

private theorem r2980 (P : Nat → Prop)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c36 : C36 P)
    (c35 : C35 P)
    (c1618 : C1618 P)
    (c1584 : C1584 P)
    (c20 : C20 P)
    (c1620 : C1620 P)
    (c1600 : C1600 P)
    (c28 : C28 P)
    (c1598 : C1598 P)
    (c1582 : C1582 P)
    (c58 : C58 P)
    (c2667 : C2667 P)
    (c2951 : C2951 P)
    (c1561 : C1561 P)
    (c2947 : C2947 P)
    (c2948 : C2948 P)
    (c1572 : C1572 P)
    (c1589 : C1589 P)
    (c1605 : C1605 P)
    (c2959 : C2959 P)
    : C2980 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 14 := fun opp => c31 opp arg2
  have u1 : ¬ P 12 := fun opp => c25 opp u0
  have u2 : ¬ P 11 := fun opp => c23 opp u1
  have u3 : ¬ P 17 := fun opp => c36 opp arg1
  have u4 : ¬ P 16 := fun opp => c35 opp u3
  have u5 : ¬ P 244 := fun opp => c1618 opp u2 u4
  have u6 : ¬ P 251 := fun opp => c1584 opp u2 u4
  have u7 : ¬ P 10 := fun opp => c20 opp u2
  have u8 : ¬ P 243 := fun opp => c1620 opp u7 u4
  have u9 : ¬ P 247 := fun opp => c1600 opp u7 u4
  have u10 : ¬ P 13 := fun opp => c28 opp u0
  have u11 : ¬ P 248 := fun opp => c1598 opp u10 u4
  have u12 : ¬ P 252 := fun opp => c1582 opp u10 u4
  have u13 : P 32 := Classical.byContradiction fun opp => c58 arg0 opp
  have u14 : ¬ P 242 := fun opp => c2667 opp arg0 u1 arg2
  have u15 : P 257 := Classical.byContradiction fun opp => c2951 arg1 opp u7 arg0
  have u16 : P 30 := Classical.byContradiction fun opp => c1561 u15 u13 opp
  have u17 : ¬ P 238 := fun opp => c2947 opp u15
  have u18 : ¬ P 237 := fun opp => c2948 opp u15
  have u19 : ¬ P 254 := fun opp => c1572 opp u16 u10
  have u20 : ¬ P 250 := fun opp => c1589 opp u16 u10
  have u21 : ¬ P 246 := fun opp => c1605 opp u16 u2
  exact c2959 u17 u18 u8 u5 u9 u11 u6 u12 u21 u19 u14 u20 u10 u2 u7

private theorem r2981 (P : Nat → Prop)
    (c17 : C17 P)
    (c15 : C15 P)
    (c1570 : C1570 P)
    (c1571 : C1571 P)
    (c2902 : C2902 P)
    : C2981 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 8 := fun opp => c17 opp arg4
  have u1 : ¬ P 7 := fun opp => c15 opp u0
  have u2 : ¬ P 46 := fun opp => c1570 arg0 opp arg2
  have u3 : ¬ P 38 := fun opp => c1571 arg0 opp u1
  exact c2902 u3 u2 arg3 arg4 arg1

private theorem r2984 (P : Nat → Prop)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c31 : C31 P)
    (c28 : C28 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c15 : C15 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c46 : C46 P)
    (c159 : C159 P)
    (c183 : C183 P)
    (c177 : C177 P)
    (c171 : C171 P)
    (c165 : C165 P)
    (c36 : C36 P)
    (c35 : C35 P)
    (c1943 : C1943 P)
    (c1925 : C1925 P)
    (c11 : C11 P)
    (c1958 : C1958 P)
    (c1928 : C1928 P)
    (c8 : C8 P)
    (c1960 : C1960 P)
    (c1946 : C1946 P)
    (c51 : C51 P)
    (c252 : C252 P)
    (c276 : C276 P)
    (c270 : C270 P)
    (c264 : C264 P)
    (c258 : C258 P)
    (c2199 : C2199 P)
    (c2191 : C2191 P)
    (c2183 : C2183 P)
    (c2173 : C2173 P)
    (c1987 : C1987 P)
    (c1971 : C1971 P)
    (c2198 : C2198 P)
    (c2190 : C2190 P)
    (c2182 : C2182 P)
    (c2159 : C2159 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c1985 : C1985 P)
    (c1969 : C1969 P)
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
    : C2984 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 24 := fun opp => c47 opp arg1
  have u1 : ¬ P 22 := fun opp => c44 opp u0
  have u2 : ¬ P 21 := fun opp => c43 opp u1
  have u3 : ¬ P 20 := fun opp => c41 opp u2
  have u4 : ¬ P 14 := fun opp => c31 opp arg2
  have u5 : ¬ P 13 := fun opp => c28 opp u4
  have u6 : ¬ P 9 := fun opp => c18 opp arg2
  have u7 : ¬ P 8 := fun opp => c17 opp u6
  have u8 : ¬ P 7 := fun opp => c15 opp u7
  have u9 : ¬ P 6 := fun opp => c13 opp u7
  have u10 : ¬ P 3 := fun opp => c6 opp u9
  have u11 : ¬ P 2 := fun opp => c5 opp u10
  have u12 : ¬ P 1 := fun opp => c3 opp u11
  have u13 : ¬ P 23 := fun opp => c46 opp u0
  have u14 : ¬ P 97 := fun opp => c159 opp u12 u11 u8 u5 u13
  have u15 : ¬ P 113 := fun opp => c183 opp u12 u11 u8 u5 u13
  have u16 : ¬ P 109 := fun opp => c177 opp u12 u11 u8 u5 u13
  have u17 : ¬ P 105 := fun opp => c171 opp u12 u11 u8 u5 u13
  have u18 : ¬ P 101 := fun opp => c165 opp u12 u11 u8 u5 u13
  have u19 : ¬ P 17 := fun opp => c36 opp arg1
  have u20 : ¬ P 16 := fun opp => c35 opp u19
  have u21 : ¬ P 168 := fun opp => c1943 opp u8 u20
  have u22 : ¬ P 172 := fun opp => c1925 opp u8 u20
  have u23 : ¬ P 5 := fun opp => c11 opp u9
  have u24 : ¬ P 164 := fun opp => c1958 opp u23 u20
  have u25 : ¬ P 171 := fun opp => c1928 opp u23 u20
  have u26 : ¬ P 4 := fun opp => c8 opp u23
  have u27 : ¬ P 163 := fun opp => c1960 opp u26 u20
  have u28 : ¬ P 167 := fun opp => c1946 opp u26 u20
  have u29 : ¬ P 26 := fun opp => c51 opp arg1
  have u30 : ¬ P 157 := fun opp => c252 opp u26 u23 u8 u20 u29
  have u31 : ¬ P 173 := fun opp => c276 opp u26 u23 u8 u20 u29
  have u32 : ¬ P 169 := fun opp => c270 opp u26 u23 u8 u20 u29
  have u33 : ¬ P 165 := fun opp => c264 opp u26 u23 u8 u20 u29
  have u34 : ¬ P 161 := fun opp => c258 opp u26 u23 u8 u20 u29
  have u35 : ¬ P 95 := fun opp => c2199 opp u12 u8
  have u36 : ¬ P 99 := fun opp => c2191 opp u12 u8
  have u37 : ¬ P 103 := fun opp => c2183 opp u12 u5
  have u38 : ¬ P 107 := fun opp => c2173 opp u12 u5
  have u39 : ¬ P 155 := fun opp => c1987 opp u26 u8
  have u40 : ¬ P 159 := fun opp => c1971 opp u26 u8
  have u41 : ¬ P 96 := fun opp => c2198 opp u11 u8
  have u42 : ¬ P 100 := fun opp => c2190 opp u11 u8
  have u43 : ¬ P 104 := fun opp => c2182 opp u11 u5
  have u44 : ¬ P 111 := fun opp => c2159 opp u11 u5
  have u45 : ¬ P 12 := fun opp => c25 opp u4
  have u46 : ¬ P 11 := fun opp => c23 opp u45
  have u47 : ¬ P 10 := fun opp => c20 opp u46
  have u48 : ¬ P 156 := fun opp => c1985 opp u23 u8
  have u49 : ¬ P 160 := fun opp => c1969 opp u23 u8
  have u50 : ¬ P 108 := fun opp => c2172 opp u8 u5
  have u51 : ¬ P 112 := fun opp => c2156 opp u8 u5
  have u52 : ¬ P 110 := fun opp => c822 opp arg0
  have u53 : ¬ P 170 := fun opp => c1932 opp arg0 u3
  have u54 : ¬ P 166 := fun opp => c1947 opp arg0 u3
  have u55 : ¬ P 114 := fun opp => c2146 opp arg0 u13
  have u56 : ¬ P 106 := fun opp => c2174 opp arg0 u5
  have u57 : ¬ P 102 := fun opp => c2184 opp arg0 u8
  have u58 : ¬ P 174 := fun opp => c2723 opp arg0 u2 u13
  have u59 : P 98 := Classical.byContradiction fun opp => c154 u35 u41 u14 opp u36 u42 u18 u57 u37 u43 u17 u56 u38 u50 u16 u52 u44 u51 u15 u55
  have u60 : ¬ P 158 := fun opp => c1973 opp u59 u47
  have u61 : ¬ P 162 := fun opp => c2736 opp u59 u26 u47
  exact c247 u39 u48 u30 u60 u40 u49 u34 u61 u27 u24 u33 u54 u28 u21 u32 u53 u25 u22 u31 u58

private theorem r2985 (P : Nat → Prop)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c28 : C28 P)
    (c36 : C36 P)
    (c35 : C35 P)
    (c2980 : C2980 P)
    (c57 : C57 P)
    (c400 : C400 P)
    (c394 : C394 P)
    (c388 : C388 P)
    (c382 : C382 P)
    (c376 : C376 P)
    (c419 : C419 P)
    (c413 : C413 P)
    (c431 : C431 P)
    (c425 : C425 P)
    (c407 : C407 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1618 : C1618 P)
    (c1584 : C1584 P)
    (c1620 : C1620 P)
    (c1600 : C1600 P)
    (c1598 : C1598 P)
    (c1582 : C1582 P)
    (c1532 : C1532 P)
    (c1520 : C1520 P)
    (c1530 : C1530 P)
    (c1506 : C1506 P)
    (c1518 : C1518 P)
    (c1504 : C1504 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c1566 : C1566 P)
    (c1543 : C1543 P)
    (c1667 : C1667 P)
    (c1641 : C1641 P)
    (c1564 : C1564 P)
    (c1541 : C1541 P)
    (c18 : C18 P)
    (c17 : C17 P)
    (c779 : C779 P)
    (c1483 : C1483 P)
    (c1521 : C1521 P)
    (c1533 : C1533 P)
    (c2922 : C2922 P)
    (c402 : C402 P)
    (c1545 : C1545 P)
    : C2985 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 14 := fun opp => c31 opp arg2
  have u1 : ¬ P 12 := fun opp => c25 opp u0
  have u2 : ¬ P 11 := fun opp => c23 opp u1
  have u3 : ¬ P 10 := fun opp => c20 opp u2
  have u4 : ¬ P 13 := fun opp => c28 opp u0
  have u5 : ¬ P 17 := fun opp => c36 opp arg1
  have u6 : ¬ P 16 := fun opp => c35 opp u5
  have u7 : ¬ P 31 := fun opp => c2980 opp arg1 arg2
  have u8 : ¬ P 30 := fun opp => c57 opp u7
  have u9 : ¬ P 253 := fun opp => c400 opp u3 u2 u4 u6 u8
  have u10 : ¬ P 249 := fun opp => c394 opp u3 u2 u4 u6 u8
  have u11 : ¬ P 245 := fun opp => c388 opp u3 u2 u4 u6 u8
  have u12 : ¬ P 241 := fun opp => c382 opp u3 u2 u4 u6 u8
  have u13 : ¬ P 237 := fun opp => c376 opp u3 u2 u4 u6 u8
  have u14 : ¬ P 265 := fun opp => c419 opp u3 u1 u0 u5 u7
  have u15 : ¬ P 261 := fun opp => c413 opp u3 u1 u0 u5 u7
  have u16 : ¬ P 273 := fun opp => c431 opp u3 u1 u0 u5 u7
  have u17 : ¬ P 269 := fun opp => c425 opp u3 u1 u0 u5 u7
  have u18 : ¬ P 257 := fun opp => c407 opp u3 u1 u0 u5 u7
  have u19 : ¬ P 24 := fun opp => c47 opp arg1
  have u20 : ¬ P 22 := fun opp => c44 opp u19
  have u21 : ¬ P 21 := fun opp => c43 opp u20
  have u22 : ¬ P 20 := fun opp => c41 opp u21
  have u23 : ¬ P 244 := fun opp => c1618 opp u2 u6
  have u24 : ¬ P 251 := fun opp => c1584 opp u2 u6
  have u25 : ¬ P 243 := fun opp => c1620 opp u3 u6
  have u26 : ¬ P 247 := fun opp => c1600 opp u3 u6
  have u27 : ¬ P 248 := fun opp => c1598 opp u4 u6
  have u28 : ¬ P 252 := fun opp => c1582 opp u4 u6
  have u29 : ¬ P 263 := fun opp => c1532 opp u3 u5
  have u30 : ¬ P 267 := fun opp => c1520 opp u3 u5
  have u31 : ¬ P 264 := fun opp => c1530 opp u1 u5
  have u32 : ¬ P 271 := fun opp => c1506 opp u1 u5
  have u33 : ¬ P 268 := fun opp => c1518 opp u0 u5
  have u34 : ¬ P 272 := fun opp => c1504 opp u0 u5
  have u35 : ¬ P 235 := fun opp => c1669 opp u3 u4
  have u36 : ¬ P 239 := fun opp => c1643 opp u3 u4
  have u37 : ¬ P 255 := fun opp => c1566 opp u3 u0
  have u38 : ¬ P 259 := fun opp => c1543 opp u3 u0
  have u39 : ¬ P 236 := fun opp => c1667 opp u2 u4
  have u40 : ¬ P 240 := fun opp => c1641 opp u2 u4
  have u41 : ¬ P 256 := fun opp => c1564 opp u1 u0
  have u42 : ¬ P 260 := fun opp => c1541 opp u1 u0
  have u43 : ¬ P 9 := fun opp => c18 opp arg2
  have u44 : ¬ P 8 := fun opp => c17 opp u43
  have u45 : ¬ P 270 := fun opp => c779 opp arg0
  have u46 : ¬ P 274 := fun opp => c1483 opp arg0 u7
  have u47 : ¬ P 266 := fun opp => c1521 opp arg0 u5
  have u48 : ¬ P 262 := fun opp => c1533 opp arg0 u0
  have u49 : P 238 := Classical.byContradiction fun opp => c2922 arg0 opp u35 u36 u9 u10 u11 u12 u13 u25 u26 u43 u23 u24 u22 u39 u40 u27 u28 u44
  have u50 : P 258 := Classical.byContradiction fun opp => c402 u37 u41 u18 opp u38 u42 u15 u48 u29 u31 u14 u47 u30 u33 u17 u45 u32 u34 u16 u46
  exact c1545 u50 u49 arg2

private theorem r2987 (P : Nat → Prop)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c1737 : C1737 P)
    (c1742 : C1742 P)
    (c1755 : C1755 P)
    (c1759 : C1759 P)
    (c1772 : C1772 P)
    (c1775 : C1775 P)
    (c1785 : C1785 P)
    (c1788 : C1788 P)
    (c2913 : C2913 P)
    : C2987 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12
  have u0 : ¬ P 9 := fun opp => c18 opp arg12
  have u1 : ¬ P 8 := fun opp => c17 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 14 := fun opp => c31 opp arg12
  have u4 : ¬ P 12 := fun opp => c25 opp u3
  have u5 : ¬ P 214 := fun opp => c1737 opp arg0 u0
  have u6 : ¬ P 213 := fun opp => c1742 opp arg0 u0
  have u7 : ¬ P 210 := fun opp => c1755 opp arg0 u0
  have u8 : ¬ P 209 := fun opp => c1759 opp arg0 u0
  have u9 : ¬ P 206 := fun opp => c1772 opp arg0 u2
  have u10 : ¬ P 205 := fun opp => c1775 opp arg0 u2
  have u11 : ¬ P 202 := fun opp => c1785 opp arg0 u2
  have u12 : ¬ P 201 := fun opp => c1788 opp arg0 u2
  exact c2913 arg1 u12 u11 u10 u9 u8 u7 u6 u5 arg11 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg12 u2 u4

private theorem r2988 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c1043 : C1043 P)
    (c1038 : C1038 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c1465 : C1465 P)
    (c1461 : C1461 P)
    (c1454 : C1454 P)
    (c1452 : C1452 P)
    (c1446 : C1446 P)
    (c1442 : C1442 P)
    (c1437 : C1437 P)
    (c1433 : C1433 P)
    (c2980 : C2980 P)
    (c57 : C57 P)
    (c1477 : C1477 P)
    (c49 : C49 P)
    (c1015 : C1015 P)
    (c1022 : C1022 P)
    (c1028 : C1028 P)
    (c1032 : C1032 P)
    (c2912 : C2912 P)
    : C2988 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : ¬ P 24 := fun opp => c47 opp arg2
  have u2 : ¬ P 22 := fun opp => c44 opp u1
  have u3 : ¬ P 385 := fun opp => c1043 opp arg1 u2
  have u4 : ¬ P 386 := fun opp => c1038 opp arg1 u2
  have u5 : ¬ P 14 := fun opp => c31 opp arg3
  have u6 : ¬ P 12 := fun opp => c25 opp u5
  have u7 : ¬ P 281 := fun opp => c1465 opp arg1 u6
  have u8 : ¬ P 282 := fun opp => c1461 opp arg1 u6
  have u9 : ¬ P 285 := fun opp => c1454 opp arg1 u6
  have u10 : ¬ P 286 := fun opp => c1452 opp arg1 u6
  have u11 : ¬ P 289 := fun opp => c1446 opp arg1 arg3
  have u12 : ¬ P 290 := fun opp => c1442 opp arg1 arg3
  have u13 : ¬ P 293 := fun opp => c1437 opp arg1 arg3
  have u14 : ¬ P 294 := fun opp => c1433 opp arg1 arg3
  have u15 : ¬ P 31 := fun opp => c2980 opp arg2 arg3
  have u16 : ¬ P 30 := fun opp => c57 opp u15
  have u17 : ¬ P 277 := fun opp => c1477 opp u0 u16
  have u18 : ¬ P 25 := fun opp => c49 opp arg0
  have u19 : ¬ P 394 := fun opp => c1015 opp arg1 u18
  have u20 : ¬ P 393 := fun opp => c1022 opp arg1 u18
  have u21 : ¬ P 390 := fun opp => c1028 opp arg1 u18
  have u22 : ¬ P 389 := fun opp => c1032 opp arg1 u18
  exact c2912 arg0 u17 u7 u8 u9 u10 u11 u12 u13 u14 u3 u4 u22 u21 u20 u19 arg3 u18 u6 u2

private theorem r2989 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2980 : C2980 P)
    (c57 : C57 P)
    (c1477 : C1477 P)
    (c1433 : C1433 P)
    (c1437 : C1437 P)
    (c1442 : C1442 P)
    (c1446 : C1446 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c1452 : C1452 P)
    (c1454 : C1454 P)
    (c1461 : C1461 P)
    (c1465 : C1465 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c1803 : C1803 P)
    (c2988 : C2988 P)
    (c2987 : C2987 P)
    (c43 : C43 P)
    (c2055 : C2055 P)
    (c2985 : C2985 P)
    (c2984 : C2984 P)
    (c18 : C18 P)
    (c36 : C36 P)
    (c2953 : C2953 P)
    (c2981 : C2981 P)
    (c2918 : C2918 P)
    (c23 : C23 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2059 : C2059 P)
    (c2049 : C2049 P)
    (c2041 : C2041 P)
    (c2030 : C2030 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2037 : C2037 P)
    (c2008 : C2008 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2023 : C2023 P)
    (c2004 : C2004 P)
    (c227 : C227 P)
    (c233 : C233 P)
    (c239 : C239 P)
    (c245 : C245 P)
    (c2921 : C2921 P)
    (c2923 : C2923 P)
    (c1545 : C1545 P)
    (c92 : C92 P)
    (c2895 : C2895 P)
    : C2989 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : ¬ P 31 := fun opp => c2980 opp arg2 arg3
  have u2 : ¬ P 30 := fun opp => c57 opp u1
  have u3 : ¬ P 277 := fun opp => c1477 opp u0 u2
  have u4 : ¬ P 294 := fun opp => c1433 opp arg1 arg3
  have u5 : ¬ P 293 := fun opp => c1437 opp arg1 arg3
  have u6 : ¬ P 290 := fun opp => c1442 opp arg1 arg3
  have u7 : ¬ P 289 := fun opp => c1446 opp arg1 arg3
  have u8 : ¬ P 14 := fun opp => c31 opp arg3
  have u9 : ¬ P 12 := fun opp => c25 opp u8
  have u10 : ¬ P 286 := fun opp => c1452 opp arg1 u9
  have u11 : ¬ P 285 := fun opp => c1454 opp arg1 u9
  have u12 : ¬ P 282 := fun opp => c1461 opp arg1 u9
  have u13 : ¬ P 281 := fun opp => c1465 opp arg1 u9
  have u14 : ¬ P 24 := fun opp => c47 opp arg2
  have u15 : ¬ P 22 := fun opp => c44 opp u14
  have u16 : ¬ P 197 := fun opp => c1803 opp arg1 u15
  have u17 : P 28 := Classical.byContradiction fun opp => c2988 opp arg1 arg2 arg3
  have u18 : P 18 := Classical.byContradiction fun opp => c2987 u17 opp u16 u13 u12 u11 u10 u7 u6 u5 u4 u3 arg3
  have u19 : ¬ P 21 := fun opp => c43 opp u15
  have u20 : ¬ P 137 := fun opp => c2055 opp u17 u19
  have u21 : ¬ P 82 := fun opp => c2985 opp arg2 arg3
  have u22 : ¬ P 70 := fun opp => c2984 opp arg2 arg3
  have u23 : ¬ P 9 := fun opp => c18 opp arg3
  have u24 : ¬ P 17 := fun opp => c36 opp arg2
  have u25 : ¬ P 58 := fun opp => c2953 u24 opp
  have u26 : ¬ P 254 := fun opp => c2981 opp u1 u19 u25 u23
  have u27 : ¬ P 66 := fun opp => c2918 opp u26 u1
  have u28 : ¬ P 11 := fun opp => c23 opp u9
  have u29 : ¬ P 8 := fun opp => c17 opp u23
  have u30 : ¬ P 6 := fun opp => c13 opp u29
  have u31 : ¬ P 5 := fun opp => c11 opp u30
  have u32 : ¬ P 3 := fun opp => c6 opp u30
  have u33 : ¬ P 2 := fun opp => c5 opp u32
  have u34 : ¬ P 1 := fun opp => c3 opp u33
  have u35 : ¬ P 0 := fun opp => c1 opp u34
  have u36 : ¬ P 73 := fun opp => c121 opp u35 u33 u31 u28 u19
  have u37 : ¬ P 69 := fun opp => c115 opp u35 u33 u31 u28 u19
  have u38 : ¬ P 65 := fun opp => c109 opp u35 u33 u31 u28 u19
  have u39 : ¬ P 61 := fun opp => c103 opp u35 u33 u31 u28 u19
  have u40 : ¬ P 57 := fun opp => c97 opp u35 u33 u31 u28 u19
  have u41 : ¬ P 55 := fun opp => c2349 opp u35 u31
  have u42 : ¬ P 59 := fun opp => c2333 opp u35 u31
  have u43 : ¬ P 63 := fun opp => c2323 opp u35 u28
  have u44 : ¬ P 67 := fun opp => c2310 opp u35 u28
  have u45 : ¬ P 64 := fun opp => c2321 opp u33 u28
  have u46 : ¬ P 71 := fun opp => c2294 opp u33 u28
  have u47 : ¬ P 135 := fun opp => c2059 opp u33 u23
  have u48 : ¬ P 139 := fun opp => c2049 opp u33 u23
  have u49 : ¬ P 143 := fun opp => c2041 opp u33 arg3
  have u50 : ¬ P 147 := fun opp => c2030 opp u33 arg3
  have u51 : ¬ P 56 := fun opp => c2347 opp u33 u31
  have u52 : ¬ P 60 := fun opp => c2331 opp u33 u31
  have u53 : ¬ P 136 := fun opp => c2058 opp u32 u23
  have u54 : ¬ P 140 := fun opp => c2048 opp u32 u23
  have u55 : ¬ P 144 := fun opp => c2037 opp u32 arg3
  have u56 : ¬ P 151 := fun opp => c2008 opp u32 arg3
  have u57 : ¬ P 68 := fun opp => c2308 opp u31 u28
  have u58 : ¬ P 72 := fun opp => c2292 opp u31 u28
  have u59 : ¬ P 148 := fun opp => c2023 opp u23 arg3
  have u60 : ¬ P 152 := fun opp => c2004 opp u23 arg3
  have u61 : ¬ P 141 := fun opp => c227 opp u33 u32 u23 arg3 arg0
  have u62 : ¬ P 145 := fun opp => c233 opp u33 u32 u23 arg3 arg0
  have u63 : ¬ P 149 := fun opp => c239 opp u33 u32 u23 arg3 arg0
  have u64 : ¬ P 153 := fun opp => c245 opp u33 u32 u23 arg3 arg0
  have u65 : P 258 := Classical.byContradiction fun opp => c2921 opp u25 u18 u49 u50 u64 u63 u62 u61 u20 u59 u60 u55 u56 u23 u1
  have u66 : ¬ P 74 := fun opp => c2923 opp u21 u18 u49 u50 u64 u63 u62 u61 u20 u53 u54 u47 u48 u59 u60 u55 u56 arg2
  have u67 : ¬ P 238 := fun opp => c1545 u65 opp arg3
  have u68 : P 62 := Classical.byContradiction fun opp => c92 u41 u51 u40 u25 u42 u52 u39 opp u43 u45 u38 u27 u44 u57 u37 u22 u46 u58 u36 u66
  exact c2895 u68 u67 u1

private theorem r2990 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c2985 : C2985 P)
    (c2984 : C2984 P)
    (c2980 : C2980 P)
    (c18 : C18 P)
    (c36 : C36 P)
    (c2953 : C2953 P)
    (c47 : C47 P)
    (c44 : C44 P)
    (c43 : C43 P)
    (c2981 : C2981 P)
    (c2918 : C2918 P)
    (c57 : C57 P)
    (c1477 : C1477 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c121 : C121 P)
    (c115 : C115 P)
    (c109 : C109 P)
    (c103 : C103 P)
    (c97 : C97 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c2059 : C2059 P)
    (c2049 : C2049 P)
    (c2041 : C2041 P)
    (c2030 : C2030 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2058 : C2058 P)
    (c2048 : C2048 P)
    (c2037 : C2037 P)
    (c2008 : C2008 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2023 : C2023 P)
    (c2004 : C2004 P)
    (c1433 : C1433 P)
    (c1437 : C1437 P)
    (c1442 : C1442 P)
    (c1446 : C1446 P)
    (c1452 : C1452 P)
    (c1454 : C1454 P)
    (c1461 : C1461 P)
    (c1465 : C1465 P)
    (c1803 : C1803 P)
    (c2988 : C2988 P)
    (c2055 : C2055 P)
    (c2987 : C2987 P)
    (c2989 : C2989 P)
    (c2017 : C2017 P)
    (c1996 : C1996 P)
    (c2033 : C2033 P)
    (c2046 : C2046 P)
    (c2921 : C2921 P)
    (c2923 : C2923 P)
    (c1545 : C1545 P)
    (c92 : C92 P)
    (c2895 : C2895 P)
    : C2990 P := by
  intro arg0 arg1 arg2
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : ¬ P 82 := fun opp => c2985 opp arg1 arg2
  have u2 : ¬ P 70 := fun opp => c2984 opp arg1 arg2
  have u3 : ¬ P 31 := fun opp => c2980 opp arg1 arg2
  have u4 : ¬ P 9 := fun opp => c18 opp arg2
  have u5 : ¬ P 17 := fun opp => c36 opp arg1
  have u6 : ¬ P 58 := fun opp => c2953 u5 opp
  have u7 : ¬ P 24 := fun opp => c47 opp arg1
  have u8 : ¬ P 22 := fun opp => c44 opp u7
  have u9 : ¬ P 21 := fun opp => c43 opp u8
  have u10 : ¬ P 254 := fun opp => c2981 opp u3 u9 u6 u4
  have u11 : ¬ P 66 := fun opp => c2918 opp u10 u3
  have u12 : ¬ P 30 := fun opp => c57 opp u3
  have u13 : ¬ P 277 := fun opp => c1477 opp u0 u12
  have u14 : ¬ P 14 := fun opp => c31 opp arg2
  have u15 : ¬ P 12 := fun opp => c25 opp u14
  have u16 : ¬ P 11 := fun opp => c23 opp u15
  have u17 : ¬ P 8 := fun opp => c17 opp u4
  have u18 : ¬ P 6 := fun opp => c13 opp u17
  have u19 : ¬ P 5 := fun opp => c11 opp u18
  have u20 : ¬ P 3 := fun opp => c6 opp u18
  have u21 : ¬ P 2 := fun opp => c5 opp u20
  have u22 : ¬ P 1 := fun opp => c3 opp u21
  have u23 : ¬ P 0 := fun opp => c1 opp u22
  have u24 : ¬ P 73 := fun opp => c121 opp u23 u21 u19 u16 u9
  have u25 : ¬ P 69 := fun opp => c115 opp u23 u21 u19 u16 u9
  have u26 : ¬ P 65 := fun opp => c109 opp u23 u21 u19 u16 u9
  have u27 : ¬ P 61 := fun opp => c103 opp u23 u21 u19 u16 u9
  have u28 : ¬ P 57 := fun opp => c97 opp u23 u21 u19 u16 u9
  have u29 : ¬ P 55 := fun opp => c2349 opp u23 u19
  have u30 : ¬ P 59 := fun opp => c2333 opp u23 u19
  have u31 : ¬ P 63 := fun opp => c2323 opp u23 u16
  have u32 : ¬ P 67 := fun opp => c2310 opp u23 u16
  have u33 : ¬ P 64 := fun opp => c2321 opp u21 u16
  have u34 : ¬ P 71 := fun opp => c2294 opp u21 u16
  have u35 : ¬ P 135 := fun opp => c2059 opp u21 u4
  have u36 : ¬ P 139 := fun opp => c2049 opp u21 u4
  have u37 : ¬ P 143 := fun opp => c2041 opp u21 arg2
  have u38 : ¬ P 147 := fun opp => c2030 opp u21 arg2
  have u39 : ¬ P 56 := fun opp => c2347 opp u21 u19
  have u40 : ¬ P 60 := fun opp => c2331 opp u21 u19
  have u41 : ¬ P 136 := fun opp => c2058 opp u20 u4
  have u42 : ¬ P 140 := fun opp => c2048 opp u20 u4
  have u43 : ¬ P 144 := fun opp => c2037 opp u20 arg2
  have u44 : ¬ P 151 := fun opp => c2008 opp u20 arg2
  have u45 : ¬ P 68 := fun opp => c2308 opp u19 u16
  have u46 : ¬ P 72 := fun opp => c2292 opp u19 u16
  have u47 : ¬ P 148 := fun opp => c2023 opp u4 arg2
  have u48 : ¬ P 152 := fun opp => c2004 opp u4 arg2
  have u49 : ¬ P 294 := fun opp => c1433 opp arg0 arg2
  have u50 : ¬ P 293 := fun opp => c1437 opp arg0 arg2
  have u51 : ¬ P 290 := fun opp => c1442 opp arg0 arg2
  have u52 : ¬ P 289 := fun opp => c1446 opp arg0 arg2
  have u53 : ¬ P 286 := fun opp => c1452 opp arg0 u15
  have u54 : ¬ P 285 := fun opp => c1454 opp arg0 u15
  have u55 : ¬ P 282 := fun opp => c1461 opp arg0 u15
  have u56 : ¬ P 281 := fun opp => c1465 opp arg0 u15
  have u57 : ¬ P 197 := fun opp => c1803 opp arg0 u8
  have u58 : P 28 := Classical.byContradiction fun opp => c2988 opp arg0 arg1 arg2
  have u59 : ¬ P 137 := fun opp => c2055 opp u58 u9
  have u60 : P 18 := Classical.byContradiction fun opp => c2987 u58 opp u57 u56 u55 u54 u53 u52 u51 u50 u49 u13 arg2
  have u61 : P 25 := Classical.byContradiction fun opp => c2989 opp arg0 arg1 arg2
  have u62 : ¬ P 149 := fun opp => c2017 opp u61 u4
  have u63 : ¬ P 153 := fun opp => c1996 opp u61 u4
  have u64 : ¬ P 145 := fun opp => c2033 opp u61 u20
  have u65 : ¬ P 141 := fun opp => c2046 opp u61 u20
  have u66 : P 258 := Classical.byContradiction fun opp => c2921 opp u6 u60 u37 u38 u63 u62 u64 u65 u59 u47 u48 u43 u44 u4 u3
  have u67 : ¬ P 74 := fun opp => c2923 opp u1 u60 u37 u38 u63 u62 u64 u65 u59 u41 u42 u35 u36 u47 u48 u43 u44 arg1
  have u68 : ¬ P 238 := fun opp => c1545 u66 opp arg2
  have u69 : P 62 := Classical.byContradiction fun opp => c92 u29 u39 u28 u6 u30 u40 u27 opp u31 u33 u26 u11 u32 u45 u25 u2 u34 u46 u24 u67
  exact c2895 u69 u68 u3

private theorem r2991 (P : Nat → Prop)
    (c2944 : C2944 P)
    (c2980 : C2980 P)
    (c2990 : C2990 P)
    (c54 : C54 P)
    (c2911 : C2911 P)
    (c49 : C49 P)
    : C2991 P := by
  intro arg0 arg1
  have u0 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u1 : ¬ P 31 := fun opp => c2980 opp arg0 arg1
  have u2 : ¬ P 32 := fun opp => c2990 opp arg0 arg1
  have u3 : ¬ P 28 := fun opp => c54 opp u2
  have u4 : P 25 := Classical.byContradiction fun opp => c2911 u2 arg1 opp u1 u0
  exact c49 u4 u3

private theorem r2993 (P : Nat → Prop)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c8 : C8 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c2393 : C2393 P)
    (c2385 : C2385 P)
    (c31 : C31 P)
    (c25 : C25 P)
    (c23 : C23 P)
    (c20 : C20 P)
    (c2377 : C2377 P)
    (c2367 : C2367 P)
    (c2375 : C2375 P)
    (c2357 : C2357 P)
    (c2391 : C2391 P)
    (c2383 : C2383 P)
    (c2365 : C2365 P)
    (c2355 : C2355 P)
    (c15 : C15 P)
    (c28 : C28 P)
    (c97 : C97 P)
    (c2340 : C2340 P)
    (c2342 : C2342 P)
    (c42 : C42 P)
    (c2822 : C2822 P)
    (c2824 : C2824 P)
    (c2343 : C2343 P)
    (c2350 : C2350 P)
    (c2352 : C2352 P)
    (c2358 : C2358 P)
    (c2361 : C2361 P)
    (c2371 : C2371 P)
    (c2380 : C2380 P)
    (c61 : C61 P)
    : C2993 P := by
  intro arg0 arg1
  have u0 : ¬ P 9 := fun opp => c18 opp arg1
  have u1 : ¬ P 8 := fun opp => c17 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 5 := fun opp => c11 opp u2
  have u4 : ¬ P 4 := fun opp => c8 opp u3
  have u5 : ¬ P 3 := fun opp => c6 opp u2
  have u6 : ¬ P 2 := fun opp => c5 opp u5
  have u7 : ¬ P 1 := fun opp => c3 opp u6
  have u8 : ¬ P 0 := fun opp => c1 opp u7
  have u9 : ¬ P 35 := fun opp => c2393 opp u8 u4
  have u10 : ¬ P 39 := fun opp => c2385 opp u8 u4
  have u11 : ¬ P 14 := fun opp => c31 opp arg1
  have u12 : ¬ P 12 := fun opp => c25 opp u11
  have u13 : ¬ P 11 := fun opp => c23 opp u12
  have u14 : ¬ P 10 := fun opp => c20 opp u13
  have u15 : ¬ P 43 := fun opp => c2377 opp u8 u14
  have u16 : ¬ P 47 := fun opp => c2367 opp u8 u14
  have u17 : ¬ P 44 := fun opp => c2375 opp u7 u14
  have u18 : ¬ P 51 := fun opp => c2357 opp u7 u14
  have u19 : ¬ P 36 := fun opp => c2391 opp u7 u4
  have u20 : ¬ P 40 := fun opp => c2383 opp u7 u4
  have u21 : ¬ P 48 := fun opp => c2365 opp u4 u14
  have u22 : ¬ P 52 := fun opp => c2355 opp u4 u14
  have u23 : ¬ P 7 := fun opp => c15 opp u1
  have u24 : ¬ P 13 := fun opp => c28 opp u11
  have u25 : P 21 := Classical.byContradiction fun opp => c97 arg0 u8 u6 u3 u13 opp
  have u26 : ¬ P 38 := fun opp => c2340 arg0 opp u23
  have u27 : ¬ P 37 := fun opp => c2342 arg0 opp u23
  have u28 : P 23 := Classical.byContradiction fun opp => c42 u25 opp
  have u29 : ¬ P 46 := fun opp => c2822 opp u25 u6 u24
  have u30 : ¬ P 42 := fun opp => c2824 opp u25 u6 u23
  have u31 : P 20 := Classical.byContradiction fun opp => c2343 arg0 u28 opp
  have u32 : ¬ P 54 := fun opp => c2350 opp u31 u4
  have u33 : ¬ P 53 := fun opp => c2352 opp u31 u4
  have u34 : ¬ P 50 := fun opp => c2358 opp u31 u4
  have u35 : ¬ P 49 := fun opp => c2361 opp u31 u4
  have u36 : ¬ P 45 := fun opp => c2371 opp u31 u7
  have u37 : ¬ P 41 := fun opp => c2380 opp u31 u7
  exact c61 u9 u19 u27 u26 u10 u20 u37 u30 u15 u17 u36 u29 u16 u21 u35 u34 u18 u22 u33 u32

private theorem r2994 (P : Nat → Prop)
    (c103 : C103 P)
    (c2328 : C2328 P)
    : C2994 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 21 := Classical.byContradiction fun opp => c103 arg0 arg2 arg3 arg4 arg1 opp
  exact c2328 arg0 u0 arg3

private theorem r2995 (P : Nat → Prop)
    (c109 : C109 P)
    (c2316 : C2316 P)
    : C2995 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 21 := Classical.byContradiction fun opp => c109 arg0 arg2 arg3 arg4 arg1 opp
  exact c2316 arg0 u0 arg3

private theorem r2996 (P : Nat → Prop)
    (c115 : C115 P)
    (c2302 : C2302 P)
    : C2996 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 21 := Classical.byContradiction fun opp => c115 arg0 arg2 arg3 arg4 arg1 opp
  exact c2302 arg0 u0 arg4

private theorem r2997 (P : Nat → Prop)
    (c2991 : C2991 P)
    (c53 : C53 P)
    (c2979 : C2979 P)
    (c41 : C41 P)
    (c2055 : C2055 P)
    (c2137 : C2137 P)
    (c2972 : C2972 P)
    : C2997 P := by
  intro arg0 arg1
  have u0 : P 27 := Classical.byContradiction fun opp => c2991 opp arg1
  have u1 : P 28 := Classical.byContradiction fun opp => c53 u0 opp
  have u2 : P 24 := Classical.byContradiction fun opp => c2979 u0 u1 opp arg1
  have u3 : ¬ P 20 := fun opp => c41 opp arg0
  have u4 : ¬ P 137 := fun opp => c2055 opp u1 arg0
  have u5 : ¬ P 117 := fun opp => c2137 opp u0 u3
  exact c2972 u2 u4 u5 arg1

private theorem r2998 (P : Nat → Prop)
    (c18 : C18 P)
    (c17 : C17 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2997 : C2997 P)
    (c43 : C43 P)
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
    (c31 : C31 P)
    (c25 : C25 P)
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
    : C2998 P := by
  intro arg0 arg1
  have u0 : ¬ P 9 := fun opp => c18 opp arg1
  have u1 : ¬ P 8 := fun opp => c17 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : P 21 := Classical.byContradiction fun opp => c2997 opp arg1
  have u5 : P 22 := Classical.byContradiction fun opp => c43 u4 opp
  have u6 : ¬ P 81 := fun opp => c2260 opp u5 u3
  have u7 : ¬ P 82 := fun opp => c2256 opp u5 u3
  have u8 : ¬ P 85 := fun opp => c2245 opp u5 u3
  have u9 : ¬ P 86 := fun opp => c2241 opp u5 u3
  have u10 : ¬ P 89 := fun opp => c2228 opp u5 u2
  have u11 : ¬ P 90 := fun opp => c2222 opp u5 u2
  have u12 : ¬ P 93 := fun opp => c2211 opp u5 u2
  have u13 : ¬ P 94 := fun opp => c2203 opp u5 u2
  have u14 : ¬ P 2 := fun opp => c5 opp u3
  have u15 : ¬ P 1 := fun opp => c3 opp u14
  have u16 : ¬ P 0 := fun opp => c1 opp u15
  have u17 : ¬ P 75 := fun opp => c2281 opp u16 u2
  have u18 : ¬ P 79 := fun opp => c2265 opp u16 u2
  have u19 : ¬ P 14 := fun opp => c31 opp arg1
  have u20 : ¬ P 12 := fun opp => c25 opp u19
  have u21 : ¬ P 83 := fun opp => c2253 opp u16 u20
  have u22 : ¬ P 87 := fun opp => c2238 opp u16 u20
  have u23 : ¬ P 84 := fun opp => c2251 opp u3 u20
  have u24 : ¬ P 91 := fun opp => c2217 opp u3 u20
  have u25 : ¬ P 76 := fun opp => c2279 opp u3 u2
  have u26 : ¬ P 80 := fun opp => c2263 opp u3 u2
  have u27 : ¬ P 88 := fun opp => c2235 opp u2 u20
  have u28 : ¬ P 92 := fun opp => c2214 opp u2 u20
  have u29 : ¬ P 78 := fun opp => c2267 opp arg0 u0
  have u30 : ¬ P 77 := fun opp => c2272 opp arg0 u0
  exact c123 u17 u25 u30 u29 u18 u26 u6 u7 u21 u23 u8 u9 u22 u27 u10 u11 u24 u28 u12 u13

private theorem r2999 (P : Nat → Prop)
    (c18 : C18 P)
    (c31 : C31 P)
    (c17 : C17 P)
    (c25 : C25 P)
    (c13 : C13 P)
    (c23 : C23 P)
    (c6 : C6 P)
    (c11 : C11 P)
    (c2292 : C2292 P)
    (c2308 : C2308 P)
    (c5 : C5 P)
    (c2331 : C2331 P)
    (c2347 : C2347 P)
    (c3 : C3 P)
    (c2294 : C2294 P)
    (c2321 : C2321 P)
    (c1 : C1 P)
    (c2310 : C2310 P)
    (c2323 : C2323 P)
    (c2333 : C2333 P)
    (c2349 : C2349 P)
    (c2993 : C2993 P)
    (c2994 : C2994 P)
    (c2995 : C2995 P)
    (c2996 : C2996 P)
    (c2997 : C2997 P)
    (c2289 : C2289 P)
    (c2297 : C2297 P)
    (c2312 : C2312 P)
    (c2998 : C2998 P)
    (c2283 : C2283 P)
    (c92 : C92 P)
    (c2325 : C2325 P)
    : C2999 P := by
  intro arg0
  have u0 : ¬ P 9 := fun opp => c18 opp arg0
  have u1 : ¬ P 14 := fun opp => c31 opp arg0
  have u2 : ¬ P 8 := fun opp => c17 opp u0
  have u3 : ¬ P 12 := fun opp => c25 opp u1
  have u4 : ¬ P 6 := fun opp => c13 opp u2
  have u5 : ¬ P 11 := fun opp => c23 opp u3
  have u6 : ¬ P 3 := fun opp => c6 opp u4
  have u7 : ¬ P 5 := fun opp => c11 opp u4
  have u8 : ¬ P 72 := fun opp => c2292 opp u7 u5
  have u9 : ¬ P 68 := fun opp => c2308 opp u7 u5
  have u10 : ¬ P 2 := fun opp => c5 opp u6
  have u11 : ¬ P 60 := fun opp => c2331 opp u10 u7
  have u12 : ¬ P 56 := fun opp => c2347 opp u10 u7
  have u13 : ¬ P 1 := fun opp => c3 opp u10
  have u14 : ¬ P 71 := fun opp => c2294 opp u10 u5
  have u15 : ¬ P 64 := fun opp => c2321 opp u10 u5
  have u16 : ¬ P 0 := fun opp => c1 opp u13
  have u17 : ¬ P 67 := fun opp => c2310 opp u16 u5
  have u18 : ¬ P 63 := fun opp => c2323 opp u16 u5
  have u19 : ¬ P 59 := fun opp => c2333 opp u16 u7
  have u20 : ¬ P 55 := fun opp => c2349 opp u16 u7
  have u21 : ¬ P 57 := fun opp => c2993 opp arg0
  have u22 : ¬ P 61 := fun opp => c2994 opp u5 u16 u10 u7
  have u23 : ¬ P 65 := fun opp => c2995 opp u5 u16 u10 u7
  have u24 : ¬ P 69 := fun opp => c2996 opp u5 u16 u10 u7
  have u25 : P 21 := Classical.byContradiction fun opp => c2997 opp arg0
  have u26 : ¬ P 73 := fun opp => c2289 opp u25 u7
  have u27 : ¬ P 70 := fun opp => c2297 opp u25 u7
  have u28 : ¬ P 66 := fun opp => c2312 opp u25 u10
  have u29 : ¬ P 58 := fun opp => c2998 opp arg0
  have u30 : ¬ P 74 := fun opp => c2283 opp u25 u7
  have u31 : P 62 := Classical.byContradiction fun opp => c92 u20 u12 u21 u29 u19 u11 u22 opp u18 u15 u23 u28 u17 u9 u24 u27 u14 u8 u26 u30
  exact c2325 u31 u25 u10

private theorem r3000 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c32 : C32 P)
    : C3000 P := by
  intro arg0
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c32 u0 arg0

private theorem r3001 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c33 : C33 P)
    : C3001 P := by
  intro arg0
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  exact c33 u0 arg0

private theorem r3002 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c1450 : C1450 P)
    : C3002 P := by
  intro arg0
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  exact c1450 arg0 u1 u0

private theorem r3003 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c49 : C49 P)
    : C3003 P := by
  intro arg0
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  exact c49 u0 arg0

private theorem r3004 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c3003 : C3003 P)
    (c1036 : C1036 P)
    : C3004 P := by
  intro arg0
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  exact c1036 arg0 u1 u0

theorem deriveD2 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB10 : B10 P)
    (hB15 : B15 P)
    (hB17 : B17 P)
    (hB18 : B18 P)
    (hB2 : B2 P)
    (hB21 : B21 P)
    (hB22 : B22 P)
    (hB23 : B23 P)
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
    (hB46 : B46 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB5 : B5 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB53 : B53 P)
    (hB54 : B54 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD0 : D0 P)
    (hD1 : D1 P)
    : D2 P := by
  have c2965 := r2965 P hD1.c2943 hD1.c2944 hB15.c717 hB15.c714
  have c2968 := r2968 P hB0.c16 hB0.c13 hB0.c6 hB0.c25 hB0.c32 hB0.c7 hB43.c1974 hB0.c2 hB0.c1 hB51.c2338 hB51.c2337 hB0.c9 hD1.c2953 hD1.c2960 hB43.c1949 hB43.c1954 hB43.c1966 hB0.c14 hB42.c1915 hB42.c1922 hB42.c1933 hB43.c1938 hB43.c1963 hB48.c2192 hB48.c2194 hB61.c2773 hB47.c2156 hB48.c2172 hB48.c2173 hB48.c2183 hB47.c2159 hB48.c2182 hB48.c2191 hB48.c2199 hD1.c2963 hB0.c42 hB1.c50 hB43.c1979 hD1.c2961 hB0.c41 hB0.c36 hB1.c53 hB1.c55 hB0.c37 hB0.c39 hD1.c2946 hB1.c58 hB0.c44 c2965
  have c2969 := r2969 P hD1.c2944 hD1.c2943 hB48.c2192 hB48.c2194 hB0.c7 hB0.c2 hB61.c2773 hB0.c1 hB51.c2338 hB0.c14 hB47.c2156 hB48.c2172 hB48.c2173 hB48.c2183 hB47.c2159 hB48.c2182 hB48.c2191 hB48.c2199 hD1.c2963 hB0.c32 hB21.c982 hB43.c1974 hB51.c2337 hB0.c9 hD1.c2953 hD1.c2960 hB43.c1949 hB43.c1954 hB43.c1966 hB42.c1915 hB42.c1922 hB42.c1933 hB43.c1938 hB43.c1963 hB0.c42 hB1.c50 hB43.c1979 hD1.c2961 hB21.c959 hB0.c41 hB0.c36 hB1.c53 hB1.c55 hB0.c37 hB0.c39 hD1.c2946 hB1.c58 hB0.c16 hB0.c25 hB0.c13 hB49.c2214 hB49.c2235 hB49.c2238 hB50.c2253 hB0.c6 hB50.c2263 hB50.c2279 hB50.c2265 hB50.c2281 hB49.c2217 hB50.c2251 c2968 hD1.c2964 hB50.c2275 hB54.c2435 hB50.c2267 hB15.c715 hB48.c2203 hB49.c2211 hB49.c2222 hB49.c2228 hB49.c2241 hB49.c2245 hB50.c2256 hB50.c2260 hB2.c123
  have c2970 := r2970 P hB21.c965 hB21.c966
  have c2971 := r2971 P hD1.c2943 hD1.c2953 hD1.c2960 hB1.c50 hB48.c2192 hB48.c2194 hB0.c7 hB0.c2 hB61.c2773 hB0.c1 hB51.c2338 hB0.c14 hB47.c2156 hB48.c2172 hB48.c2173 hB48.c2183 hB47.c2159 hB48.c2182 hB48.c2191 hB48.c2199 hD1.c2963 hB0.c42 hB21.c959 hB0.c37 hB0.c39 hB30.c1385 hB30.c1373 hB51.c2337 hB29.c1340 hB0.c36 hB1.c53 hB1.c55 hB0.c32 hB30.c1355 hB30.c1369 hB30.c1359 hB30.c1366 hB30.c1367 hB30.c1394 hB31.c1407 hB31.c1416 hB31.c1425 hB21.c982 c2969 hB0.c29 hB30.c1388 hB31.c1410 hB31.c1427 hB30.c1352 hB30.c1390 hB31.c1412 hB31.c1430 hD1.c2964 hB10.c464 c2970
  have c2972 := r2972 P hB0.c18 hB0.c17 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB47.c2143 hB47.c2127 hB0.c31 hB47.c2117 hB46.c2100 hB45.c2059 hB45.c2049 hB45.c2041 hB45.c2030 hB45.c2058 hB45.c2048 hB45.c2037 hB44.c2008 hB46.c2113 hB46.c2081 hB46.c2095 hB46.c2075 hB0.c28 hB44.c2023 hB44.c2004 hB1.c48 hB46.c2084 hB46.c2104 hB47.c2120 hB44.c2013 hB44.c2017 hB44.c1992 hB44.c1996 hB45.c2031 hB45.c2033 hB45.c2043 hB45.c2046 hD1.c2954 hB4.c216 hB45.c2050
  have c2973 := r2973 P hD1.c2943 hD1.c2944 hB15.c712 hB15.c713
  have c2976 := r2976 P hB0.c17 hB0.c13 hB0.c11 hB0.c8 hB0.c15 hD1.c2960 hB60.c2745 hB61.c2747 hB42.c1915 hB42.c1922 hB42.c1933 hB43.c1938 hB43.c1949 hB43.c1954 hB43.c1966 hD1.c2961
  have c2977 := r2977 P hB0.c18 hB0.c17 hB0.c13 hB0.c11 hB0.c8 hB0.c31 hB0.c25 hB0.c23 hB0.c20 hB0.c6 hD1.c2927 hB34.c1549 hB34.c1558 hD1.c2932
  have c2978 := r2978 P c2973 hB1.c50
  have c2979 := r2979 P hB1.c55 hB1.c54 hB0.c44 hB0.c43 hB0.c41 hB1.c46 hB0.c18 hB0.c17 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB0.c11 hB0.c8 hB0.c31 hB0.c25 hB0.c23 hB0.c20 hB0.c15 hB0.c28 hB1.c52 hB60.c2739 hB40.c1816 hB40.c1826 hB40.c1841 hB41.c1846 hB41.c1861 hB41.c1865 hB41.c1882 hB41.c1886 hB42.c1903 c2977 hB0.c37 hD1.c2960 c2976 hB0.c39 c2978
  have c2980 := r2980 P hB0.c31 hB0.c25 hB0.c23 hB0.c36 hB0.c35 hB35.c1618 hB35.c1584 hB0.c20 hB35.c1620 hB35.c1600 hB0.c28 hB35.c1598 hB35.c1582 hB1.c58 hB59.c2667 hD1.c2951 hB34.c1561 hD1.c2947 hD1.c2948 hB34.c1572 hB35.c1589 hB35.c1605 hD1.c2959
  have c2981 := r2981 P hB0.c17 hB0.c15 hB34.c1570 hB34.c1571 hD0.c2902
  have c2984 := r2984 P hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB0.c31 hB0.c28 hB0.c18 hB0.c17 hB0.c15 hB0.c13 hB0.c6 hB0.c5 hB0.c3 hB1.c46 hB3.c159 hB4.c183 hB3.c177 hB3.c171 hB3.c165 hB0.c36 hB0.c35 hB43.c1943 hB42.c1925 hB0.c11 hB43.c1958 hB42.c1928 hB0.c8 hB43.c1960 hB43.c1946 hB1.c51 hB5.c252 hB6.c276 hB5.c270 hB5.c264 hB5.c258 hB48.c2199 hB48.c2191 hB48.c2183 hB48.c2173 hB44.c1987 hB43.c1971 hB48.c2198 hB48.c2190 hB48.c2182 hB47.c2159 hB0.c25 hB0.c23 hB0.c20 hB44.c1985 hB43.c1969 hB48.c2172 hB47.c2156 hB18.c822 hB42.c1932 hB43.c1947 hB47.c2146 hB48.c2174 hB48.c2184 hB60.c2723 hB3.c154 hB43.c1973 hB60.c2736 hB5.c247
  have c2985 := r2985 P hB0.c31 hB0.c25 hB0.c23 hB0.c20 hB0.c28 hB0.c36 hB0.c35 c2980 hB1.c57 hB8.c400 hB8.c394 hB8.c388 hB8.c382 hB8.c376 hB9.c419 hB9.c413 hB9.c431 hB9.c425 hB9.c407 hB1.c47 hB0.c44 hB0.c43 hB0.c41 hB35.c1618 hB35.c1584 hB35.c1620 hB35.c1600 hB35.c1598 hB35.c1582 hB34.c1532 hB33.c1520 hB33.c1530 hB33.c1506 hB33.c1518 hB33.c1504 hB37.c1669 hB36.c1643 hB34.c1566 hB34.c1543 hB37.c1667 hB36.c1641 hB34.c1564 hB34.c1541 hB0.c18 hB0.c17 hB17.c779 hB32.c1483 hB33.c1521 hB34.c1533 hD0.c2922 hB8.c402 hB34.c1545
  have c2987 := r2987 P hB0.c18 hB0.c17 hB0.c13 hB0.c31 hB0.c25 hB38.c1737 hB38.c1742 hB38.c1755 hB39.c1759 hB39.c1772 hB39.c1775 hB39.c1785 hB39.c1788 hD0.c2913
  have c2988 := r2988 P hD1.c2943 hB1.c47 hB0.c44 hB23.c1043 hB23.c1038 hB0.c31 hB0.c25 hB32.c1465 hB32.c1461 hB32.c1454 hB32.c1452 hB32.c1446 hB32.c1442 hB31.c1437 hB31.c1433 c2980 hB1.c57 hB32.c1477 hB1.c49 hB22.c1015 hB22.c1022 hB22.c1028 hB22.c1032 hD0.c2912
  have c2989 := r2989 P hD1.c2943 c2980 hB1.c57 hB32.c1477 hB31.c1433 hB31.c1437 hB32.c1442 hB32.c1446 hB0.c31 hB0.c25 hB32.c1452 hB32.c1454 hB32.c1461 hB32.c1465 hB1.c47 hB0.c44 hB40.c1803 c2988 c2987 hB0.c43 hB45.c2055 c2985 c2984 hB0.c18 hB0.c36 hD1.c2953 c2981 hD0.c2918 hB0.c23 hB0.c17 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB52.c2349 hB51.c2333 hB51.c2323 hB51.c2310 hB51.c2321 hB50.c2294 hB45.c2059 hB45.c2049 hB45.c2041 hB45.c2030 hB52.c2347 hB51.c2331 hB45.c2058 hB45.c2048 hB45.c2037 hB44.c2008 hB51.c2308 hB50.c2292 hB44.c2023 hB44.c2004 hB5.c227 hB5.c233 hB5.c239 hB5.c245 hD0.c2921 hD0.c2923 hB34.c1545 hB2.c92 hD0.c2895
  have c2990 := r2990 P hD1.c2943 c2985 c2984 c2980 hB0.c18 hB0.c36 hD1.c2953 hB1.c47 hB0.c44 hB0.c43 c2981 hD0.c2918 hB1.c57 hB32.c1477 hB0.c31 hB0.c25 hB0.c23 hB0.c17 hB0.c13 hB0.c11 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB2.c121 hB2.c115 hB2.c109 hB2.c103 hB2.c97 hB52.c2349 hB51.c2333 hB51.c2323 hB51.c2310 hB51.c2321 hB50.c2294 hB45.c2059 hB45.c2049 hB45.c2041 hB45.c2030 hB52.c2347 hB51.c2331 hB45.c2058 hB45.c2048 hB45.c2037 hB44.c2008 hB51.c2308 hB50.c2292 hB44.c2023 hB44.c2004 hB31.c1433 hB31.c1437 hB32.c1442 hB32.c1446 hB32.c1452 hB32.c1454 hB32.c1461 hB32.c1465 hB40.c1803 c2988 hB45.c2055 c2987 c2989 hB44.c2017 hB44.c1996 hB45.c2033 hB45.c2046 hD0.c2921 hD0.c2923 hB34.c1545 hB2.c92 hD0.c2895
  have c2991 := r2991 P hD1.c2944 c2980 c2990 hB1.c54 hD0.c2911 hB1.c49
  have c2993 := r2993 P hB0.c18 hB0.c17 hB0.c13 hB0.c11 hB0.c8 hB0.c6 hB0.c5 hB0.c3 hB0.c1 hB53.c2393 hB52.c2385 hB0.c31 hB0.c25 hB0.c23 hB0.c20 hB52.c2377 hB52.c2367 hB52.c2375 hB52.c2357 hB53.c2391 hB52.c2383 hB52.c2365 hB52.c2355 hB0.c15 hB0.c28 hB2.c97 hB51.c2340 hB52.c2342 hB0.c42 hB62.c2822 hB62.c2824 hB52.c2343 hB52.c2350 hB52.c2352 hB52.c2358 hB52.c2361 hB52.c2371 hB52.c2380 hB1.c61
  have c2994 := r2994 P hB2.c103 hB51.c2328
  have c2995 := r2995 P hB2.c109 hB51.c2316
  have c2996 := r2996 P hB2.c115 hB51.c2302
  have c2997 := r2997 P c2991 hB1.c53 c2979 hB0.c41 hB45.c2055 hB47.c2137 c2972
  have c2998 := r2998 P hB0.c18 hB0.c17 hB0.c13 hB0.c6 c2997 hB0.c43 hB50.c2260 hB50.c2256 hB49.c2245 hB49.c2241 hB49.c2228 hB49.c2222 hB49.c2211 hB48.c2203 hB0.c5 hB0.c3 hB0.c1 hB50.c2281 hB50.c2265 hB0.c31 hB0.c25 hB50.c2253 hB49.c2238 hB50.c2251 hB49.c2217 hB50.c2279 hB50.c2263 hB49.c2235 hB49.c2214 hB50.c2267 hB50.c2272 hB2.c123
  have c2999 := r2999 P hB0.c18 hB0.c31 hB0.c17 hB0.c25 hB0.c13 hB0.c23 hB0.c6 hB0.c11 hB50.c2292 hB51.c2308 hB0.c5 hB51.c2331 hB52.c2347 hB0.c3 hB50.c2294 hB51.c2321 hB0.c1 hB51.c2310 hB51.c2323 hB51.c2333 hB52.c2349 c2993 c2994 c2995 c2996 c2997 hB50.c2289 hB51.c2297 hB51.c2312 c2998 hB50.c2283 hB2.c92 hB51.c2325
  have c3000 := r3000 P c2999 hB0.c32
  have c3001 := r3001 P c2999 hB0.c33
  have c3002 := r3002 P c2999 c3001 hB32.c1450
  have c3003 := r3003 P c3000 hB1.c49
  have c3004 := r3004 P c3000 c3003 hB23.c1036
  exact ⟨c2965, c2968, c2969, c2970, c2971, c2972, c2973, c2976, c2977, c2978, c2979, c2980, c2981, c2984, c2985, c2987, c2988, c2989, c2990, c2991, c2993, c2994, c2995, c2996, c2997, c2998, c2999, c3000, c3001, c3002, c3003, c3004⟩
end E827Upper.Ordinary.RUP
