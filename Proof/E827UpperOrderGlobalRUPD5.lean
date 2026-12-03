module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3093 (P : Nat → Prop)
    (c2 : C2 P)
    (c19 : C19 P)
    (c91 : C91 P)
    (c85 : C85 P)
    (c82 : C82 P)
    (c79 : C79 P)
    (c76 : C76 P)
    (c73 : C73 P)
    (c70 : C70 P)
    (c67 : C67 P)
    (c64 : C64 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c4 : C4 P)
    (c10 : C10 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c2366 : C2366 P)
    (c2354 : C2354 P)
    (c2376 : C2376 P)
    (c2356 : C2356 P)
    (c2392 : C2392 P)
    (c2384 : C2384 P)
    (c1945 : C1945 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c1924 : C1924 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c812 : C812 P)
    (c1965 : C1965 P)
    (c2315 : C2315 P)
    (c2659 : C2659 P)
    (c2811 : C2811 P)
    (c1593 : C1593 P)
    (c1953 : C1953 P)
    (c1920 : C1920 P)
    (c247 : C247 P)
    (c3068 : C3068 P)
    (c2746 : C2746 P)
    (c2875 : C2875 P)
    (c1579 : C1579 P)
    (c61 : C61 P)
    : C3093 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 4 := Classical.byContradiction fun opp => c2 arg2 opp
  have u1 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u2 : ¬ P 54 := fun opp => c91 opp arg1 arg2 u0 arg4 u1
  have u3 : ¬ P 50 := fun opp => c85 opp arg1 arg2 u0 arg4 u1
  have u4 : ¬ P 48 := fun opp => c82 opp arg1 arg2 u0 arg4 u1
  have u5 : ¬ P 46 := fun opp => c79 opp arg1 arg2 u0 arg4 u1
  have u6 : ¬ P 44 := fun opp => c76 opp arg1 arg2 u0 arg4 u1
  have u7 : ¬ P 42 := fun opp => c73 opp arg1 arg2 u0 arg4 u1
  have u8 : ¬ P 40 := fun opp => c70 opp arg1 arg2 u0 arg4 u1
  have u9 : ¬ P 38 := fun opp => c67 opp arg1 arg2 u0 arg4 u1
  have u10 : ¬ P 36 := fun opp => c64 opp arg1 arg2 u0 arg4 u1
  have u11 : P 21 := Classical.byContradiction fun opp => c41 u1 opp
  have u12 : P 23 := Classical.byContradiction fun opp => c42 u11 opp
  have u13 : P 26 := Classical.byContradiction fun opp => c45 u12 opp
  have u14 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u15 : P 13 := Classical.byContradiction fun opp => c22 u14 opp
  have u16 : P 16 := Classical.byContradiction fun opp => c27 u15 opp
  have u17 : P 5 := Classical.byContradiction fun opp => c4 arg3 opp
  have u18 : P 7 := Classical.byContradiction fun opp => c10 u17 opp
  have u19 : ¬ P 174 := fun opp => c277 opp u0 u17 u18 u16 u13
  have u20 : ¬ P 170 := fun opp => c271 opp u0 u17 u18 u16 u13
  have u21 : ¬ P 168 := fun opp => c268 opp u0 u17 u18 u16 u13
  have u22 : ¬ P 166 := fun opp => c265 opp u0 u17 u18 u16 u13
  have u23 : ¬ P 164 := fun opp => c262 opp u0 u17 u18 u16 u13
  have u24 : ¬ P 162 := fun opp => c259 opp u0 u17 u18 u16 u13
  have u25 : ¬ P 160 := fun opp => c256 opp u0 u17 u18 u16 u13
  have u26 : ¬ P 158 := fun opp => c253 opp u0 u17 u18 u16 u13
  have u27 : ¬ P 156 := fun opp => c250 opp u0 u17 u18 u16 u13
  have u28 : ¬ P 47 := fun opp => c2366 opp arg4 u0
  have u29 : ¬ P 52 := fun opp => c2354 opp u1 arg2
  have u30 : ¬ P 43 := fun opp => c2376 opp arg4 arg2
  have u31 : ¬ P 51 := fun opp => c2356 opp arg4 arg2
  have u32 : ¬ P 35 := fun opp => c2392 opp u0 arg2
  have u33 : ¬ P 39 := fun opp => c2384 opp u0 arg2
  have u34 : ¬ P 167 := fun opp => c1945 opp u16 u18
  have u35 : ¬ P 155 := fun opp => c1986 opp u18 u17
  have u36 : ¬ P 159 := fun opp => c1970 opp u18 u17
  have u37 : ¬ P 172 := fun opp => c1924 opp u13 u17
  have u38 : ¬ P 163 := fun opp => c1959 opp u16 u17
  have u39 : ¬ P 171 := fun opp => c1927 opp u16 u17
  have u40 : ¬ P 169 := fun opp => c812 opp arg0
  have u41 : ¬ P 161 := fun opp => c1965 opp arg0 u18
  have u42 : ¬ P 45 := fun opp => c2315 arg0 opp u15
  have u43 : ¬ P 245 := fun opp => c2659 opp arg0 u1 u16
  have u44 : ¬ P 41 := fun opp => c2811 arg0 opp u15 arg2
  have u45 : ¬ P 249 := fun opp => c1593 opp arg0 u1
  have u46 : ¬ P 165 := fun opp => c1953 opp arg0 u16
  have u47 : ¬ P 173 := fun opp => c1920 opp arg0 u13
  have u48 : P 157 := Classical.byContradiction fun opp => c247 u35 u27 opp u26 u36 u25 u41 u24 u38 u23 u46 u22 u34 u21 u40 u20 u39 u37 u47 u19
  have u49 : P 253 := Classical.byContradiction fun opp => c3068 u48 opp u45 u43 u0
  have u50 : ¬ P 49 := fun opp => c2746 u48 arg0 opp arg3
  have u51 : ¬ P 53 := fun opp => c2875 u48 arg0 opp u1 arg3
  have u52 : ¬ P 37 := fun opp => c1579 u49 opp u18
  exact c61 u32 u10 u52 u9 u33 u8 u44 u7 u30 u6 u42 u5 u28 u4 u50 u3 u31 u29 u51 u2

private theorem r3098 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c4 : C4 P)
    (c11 : C11 P)
    (c2237 : C2237 P)
    (c5 : C5 P)
    (c2252 : C2252 P)
    (c2216 : C2216 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c2213 : C2213 P)
    (c2280 : C2280 P)
    (c2264 : C2264 P)
    (c2309 : C2309 P)
    (c2348 : C2348 P)
    (c2332 : C2332 P)
    (c2322 : C2322 P)
    (c2293 : C2293 P)
    (c2291 : C2291 P)
    (c2338 : C2338 P)
    (c2313 : C2313 P)
    (c2223 : C2223 P)
    (c2229 : C2229 P)
    (c2242 : C2242 P)
    (c2246 : C2246 P)
    (c2320 : C2320 P)
    (c2330 : C2330 P)
    (c2345 : C2345 P)
    (c2346 : C2346 P)
    (c2307 : C2307 P)
    (c2234 : C2234 P)
    (c2299 : C2299 P)
    (c2304 : C2304 P)
    (c2317 : C2317 P)
    (c2329 : C2329 P)
    (c2257 : C2257 P)
    (c2261 : C2261 P)
    (c2262 : C2262 P)
    (c2270 : C2270 P)
    (c2277 : C2277 P)
    (c2278 : C2278 P)
    (c2250 : C2250 P)
    (c3079 : C3079 P)
    (c3088 : C3088 P)
    (c123 : C123 P)
    (c2204 : C2204 P)
    : C3098 P := by
  intro arg0 arg1 arg2
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : P 5 := Classical.byContradiction fun opp => c4 arg1 opp
  have u3 : P 6 := Classical.byContradiction fun opp => c11 u2 opp
  have u4 : ¬ P 87 := fun opp => c2237 opp u1 u3
  have u5 : P 3 := Classical.byContradiction fun opp => c5 arg1 opp
  have u6 : ¬ P 83 := fun opp => c2252 opp u1 u5
  have u7 : ¬ P 91 := fun opp => c2216 opp u1 u5
  have u8 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u10 : P 22 := Classical.byContradiction fun opp => c43 u9 opp
  have u11 : ¬ P 92 := fun opp => c2213 opp u10 u5
  have u12 : ¬ P 75 := fun opp => c2280 opp u3 u5
  have u13 : ¬ P 79 := fun opp => c2264 opp u3 u5
  have u14 : ¬ P 67 := fun opp => c2309 opp u0 u2
  have u15 : ¬ P 55 := fun opp => c2348 opp u2 arg1
  have u16 : ¬ P 59 := fun opp => c2332 opp u2 arg1
  have u17 : ¬ P 63 := fun opp => c2322 opp u0 arg1
  have u18 : ¬ P 71 := fun opp => c2293 opp u0 arg1
  have u19 : ¬ P 72 := fun opp => c2291 opp u9 arg1
  have u20 : ¬ P 58 := fun opp => c2338 opp arg1 arg0
  have u21 : ¬ P 66 := fun opp => c2313 opp u0 arg0
  have u22 : ¬ P 90 := fun opp => c2223 opp u1 arg0
  have u23 : ¬ P 89 := fun opp => c2229 opp u1 arg0
  have u24 : ¬ P 86 := fun opp => c2242 opp u1 arg0
  have u25 : ¬ P 85 := fun opp => c2246 opp u1 arg0
  have u26 : ¬ P 64 := fun opp => c2320 opp arg1 arg0
  have u27 : ¬ P 60 := fun opp => c2330 opp arg1 arg0
  have u28 : ¬ P 57 := fun opp => c2345 opp arg1 arg0
  have u29 : ¬ P 56 := fun opp => c2346 opp arg1 arg0
  have u30 : ¬ P 68 := fun opp => c2307 opp u2 arg0
  have u31 : ¬ P 88 := fun opp => c2234 opp u3 arg0
  have u32 : ¬ P 70 := fun opp => c2299 opp u2 arg0
  have u33 : ¬ P 69 := fun opp => c2304 opp u2 arg0
  have u34 : ¬ P 65 := fun opp => c2317 opp u0 arg0
  have u35 : ¬ P 61 := fun opp => c2329 opp arg1 arg0
  have u36 : ¬ P 82 := fun opp => c2257 opp u5 arg0
  have u37 : ¬ P 81 := fun opp => c2261 opp u5 arg0
  have u38 : ¬ P 80 := fun opp => c2262 opp u5 arg0
  have u39 : ¬ P 78 := fun opp => c2270 opp u5 arg0
  have u40 : ¬ P 77 := fun opp => c2277 opp u5 arg0
  have u41 : ¬ P 76 := fun opp => c2278 opp u5 arg0
  have u42 : ¬ P 84 := fun opp => c2250 opp u5 arg0
  have u43 : ¬ P 93 := fun opp => c3079 opp u35 u34 u33 u32 u29 u27 u26 u21 u15 u16 u17 u18 u19 u20 u30 u28 u14
  have u44 : ¬ P 4 := fun opp => c3088 arg0 u37 opp u20 u30 u28 arg1
  have u45 : P 94 := Classical.byContradiction fun opp => c123 u12 u41 u40 u39 u13 u38 u37 u36 u6 u42 u25 u24 u4 u31 u23 u22 u7 u11 u43 opp
  exact c2204 u45 u8 u44

private theorem r3099 (P : Nat → Prop)
    (c3037 : C3037 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c4 : C4 P)
    (c10 : C10 P)
    (c3098 : C3098 P)
    (c1 : C1 P)
    (c2 : C2 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c3093 : C3093 P)
    (c43 : C43 P)
    (c5 : C5 P)
    (c11 : C11 P)
    (c23 : C23 P)
    (c153 : C153 P)
    (c147 : C147 P)
    (c144 : C144 P)
    (c141 : C141 P)
    (c138 : C138 P)
    (c135 : C135 P)
    (c132 : C132 P)
    (c129 : C129 P)
    (c126 : C126 P)
    (c122 : C122 P)
    (c116 : C116 P)
    (c113 : C113 P)
    (c110 : C110 P)
    (c107 : C107 P)
    (c101 : C101 P)
    (c98 : C98 P)
    (c95 : C95 P)
    (c2237 : C2237 P)
    (c1945 : C1945 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c2252 : C2252 P)
    (c2216 : C2216 P)
    (c2213 : C2213 P)
    (c2280 : C2280 P)
    (c2264 : C2264 P)
    (c1924 : C1924 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c2309 : C2309 P)
    (c2348 : C2348 P)
    (c2332 : C2332 P)
    (c2322 : C2322 P)
    (c2293 : C2293 P)
    (c2291 : C2291 P)
    (c35 : C35 P)
    (c3079 : C3079 P)
    (c92 : C92 P)
    (c2225 : C2225 P)
    (c123 : C123 P)
    (c1919 : C1919 P)
    (c1936 : C1936 P)
    (c2735 : C2735 P)
    (c2740 : C2740 P)
    (c2883 : C2883 P)
    (c247 : C247 P)
    : C3099 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : ¬ P 62 := fun opp => c3037 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg6 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 11 := Classical.byContradiction fun opp => c20 arg6 opp
  have u8 : P 13 := Classical.byContradiction fun opp => c22 u7 opp
  have u9 : P 16 := Classical.byContradiction fun opp => c27 u8 opp
  have u10 : P 5 := Classical.byContradiction fun opp => c4 arg5 opp
  have u11 : P 7 := Classical.byContradiction fun opp => c10 u10 opp
  have u12 : P 0 := Classical.byContradiction fun opp => c3098 opp arg5 arg6
  have u13 : P 1 := Classical.byContradiction fun opp => c1 u12 opp
  have u14 : P 4 := Classical.byContradiction fun opp => c2 u13 opp
  have u15 : ¬ P 174 := fun opp => c277 opp u14 u10 u11 u9 u6
  have u16 : ¬ P 170 := fun opp => c271 opp u14 u10 u11 u9 u6
  have u17 : ¬ P 168 := fun opp => c268 opp u14 u10 u11 u9 u6
  have u18 : ¬ P 166 := fun opp => c265 opp u14 u10 u11 u9 u6
  have u19 : ¬ P 164 := fun opp => c262 opp u14 u10 u11 u9 u6
  have u20 : ¬ P 162 := fun opp => c259 opp u14 u10 u11 u9 u6
  have u21 : ¬ P 160 := fun opp => c256 opp u14 u10 u11 u9 u6
  have u22 : ¬ P 158 := fun opp => c253 opp u14 u10 u11 u9 u6
  have u23 : ¬ P 156 := fun opp => c250 opp u14 u10 u11 u9 u6
  have u24 : ¬ P 65 := fun opp => c3093 opp u12 u13 arg5 arg6
  have u25 : P 22 := Classical.byContradiction fun opp => c43 u4 opp
  have u26 : P 3 := Classical.byContradiction fun opp => c5 arg5 opp
  have u27 : P 6 := Classical.byContradiction fun opp => c11 u10 opp
  have u28 : P 12 := Classical.byContradiction fun opp => c23 u7 opp
  have u29 : ¬ P 94 := fun opp => c153 opp u12 u26 u27 u28 u25
  have u30 : ¬ P 90 := fun opp => c147 opp u12 u26 u27 u28 u25
  have u31 : ¬ P 88 := fun opp => c144 opp u12 u26 u27 u28 u25
  have u32 : ¬ P 86 := fun opp => c141 opp u12 u26 u27 u28 u25
  have u33 : ¬ P 84 := fun opp => c138 opp u12 u26 u27 u28 u25
  have u34 : ¬ P 82 := fun opp => c135 opp u12 u26 u27 u28 u25
  have u35 : ¬ P 80 := fun opp => c132 opp u12 u26 u27 u28 u25
  have u36 : ¬ P 78 := fun opp => c129 opp u12 u26 u27 u28 u25
  have u37 : ¬ P 76 := fun opp => c126 opp u12 u26 u27 u28 u25
  have u38 : ¬ P 74 := fun opp => c122 opp u12 arg5 u10 u7 u4
  have u39 : ¬ P 70 := fun opp => c116 opp u12 arg5 u10 u7 u4
  have u40 : ¬ P 68 := fun opp => c113 opp u12 arg5 u10 u7 u4
  have u41 : ¬ P 66 := fun opp => c110 opp u12 arg5 u10 u7 u4
  have u42 : ¬ P 64 := fun opp => c107 opp u12 arg5 u10 u7 u4
  have u43 : ¬ P 60 := fun opp => c101 opp u12 arg5 u10 u7 u4
  have u44 : ¬ P 58 := fun opp => c98 opp u12 arg5 u10 u7 u4
  have u45 : ¬ P 56 := fun opp => c95 opp u12 arg5 u10 u7 u4
  have u46 : ¬ P 87 := fun opp => c2237 opp u28 u27
  have u47 : ¬ P 167 := fun opp => c1945 opp u9 u11
  have u48 : ¬ P 155 := fun opp => c1986 opp u11 u10
  have u49 : ¬ P 159 := fun opp => c1970 opp u11 u10
  have u50 : ¬ P 83 := fun opp => c2252 opp u28 u26
  have u51 : ¬ P 91 := fun opp => c2216 opp u28 u26
  have u52 : ¬ P 92 := fun opp => c2213 opp u25 u26
  have u53 : ¬ P 75 := fun opp => c2280 opp u27 u26
  have u54 : ¬ P 79 := fun opp => c2264 opp u27 u26
  have u55 : ¬ P 172 := fun opp => c1924 opp u6 u10
  have u56 : ¬ P 163 := fun opp => c1959 opp u9 u10
  have u57 : ¬ P 171 := fun opp => c1927 opp u9 u10
  have u58 : ¬ P 67 := fun opp => c2309 opp u7 u10
  have u59 : ¬ P 55 := fun opp => c2348 opp u10 arg5
  have u60 : ¬ P 59 := fun opp => c2332 opp u10 arg5
  have u61 : ¬ P 63 := fun opp => c2322 opp u7 arg5
  have u62 : ¬ P 71 := fun opp => c2293 opp u7 arg5
  have u63 : ¬ P 72 := fun opp => c2291 opp u4 arg5
  have u64 : P 17 := Classical.byContradiction fun opp => c35 u9 opp
  have u65 : ¬ P 93 := fun opp => c3079 opp arg1 u24 arg0 u39 u45 u43 u42 u41 u59 u60 u61 u62 u63 u44 u40 arg3 u58
  have u66 : P 73 := Classical.byContradiction fun opp => c92 u59 u45 arg3 u44 u60 u43 arg1 u0 u61 u42 u24 u41 u58 u40 arg0 u39 u62 u63 opp u38
  have u67 : ¬ P 89 := fun opp => c2225 opp u66 u64
  have u68 : P 85 := Classical.byContradiction fun opp => c123 u53 u37 arg2 u36 u54 u35 arg4 u34 u50 u33 opp u32 u46 u31 u67 u30 u51 u52 u65 u29
  have u69 : ¬ P 173 := fun opp => c1919 opp u68 u1
  have u70 : ¬ P 169 := fun opp => c1936 opp u68 u1
  have u71 : ¬ P 165 := fun opp => c2735 opp u68 u1 u9
  have u72 : ¬ P 161 := fun opp => c2740 opp u68 u1 u11
  have u73 : ¬ P 157 := fun opp => c2883 opp u68 u66 u3 u2 arg5
  exact c247 u48 u23 u73 u22 u49 u21 u72 u20 u56 u19 u71 u18 u47 u17 u70 u16 u57 u55 u69 u15

private theorem r3100 (P : Nat → Prop)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c4 : C4 P)
    (c10 : C10 P)
    (c3098 : C3098 P)
    (c1 : C1 P)
    (c2 : C2 P)
    (c277 : C277 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c265 : C265 P)
    (c262 : C262 P)
    (c259 : C259 P)
    (c256 : C256 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c172 : C172 P)
    (c166 : C166 P)
    (c184 : C184 P)
    (c181 : C181 P)
    (c179 : C179 P)
    (c178 : C178 P)
    (c175 : C175 P)
    (c173 : C173 P)
    (c169 : C169 P)
    (c167 : C167 P)
    (c163 : C163 P)
    (c161 : C161 P)
    (c160 : C160 P)
    (c157 : C157 P)
    (c155 : C155 P)
    (c1945 : C1945 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c1924 : C1924 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c2726 : C2726 P)
    (c2741 : C2741 P)
    (c1937 : C1937 P)
    (c1952 : C1952 P)
    (c3084 : C3084 P)
    (c247 : C247 P)
    (c1978 : C1978 P)
    : C3100 P := by
  intro arg0 arg1 arg2
  have u0 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u1 : P 21 := Classical.byContradiction fun opp => c41 u0 opp
  have u2 : P 23 := Classical.byContradiction fun opp => c42 u1 opp
  have u3 : P 26 := Classical.byContradiction fun opp => c45 u2 opp
  have u4 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u5 : P 13 := Classical.byContradiction fun opp => c22 u4 opp
  have u6 : P 16 := Classical.byContradiction fun opp => c27 u5 opp
  have u7 : P 5 := Classical.byContradiction fun opp => c4 arg1 opp
  have u8 : P 7 := Classical.byContradiction fun opp => c10 u7 opp
  have u9 : P 0 := Classical.byContradiction fun opp => c3098 opp arg1 arg2
  have u10 : P 1 := Classical.byContradiction fun opp => c1 u9 opp
  have u11 : P 4 := Classical.byContradiction fun opp => c2 u10 opp
  have u12 : ¬ P 174 := fun opp => c277 opp u11 u7 u8 u6 u3
  have u13 : ¬ P 170 := fun opp => c271 opp u11 u7 u8 u6 u3
  have u14 : ¬ P 168 := fun opp => c268 opp u11 u7 u8 u6 u3
  have u15 : ¬ P 166 := fun opp => c265 opp u11 u7 u8 u6 u3
  have u16 : ¬ P 164 := fun opp => c262 opp u11 u7 u8 u6 u3
  have u17 : ¬ P 162 := fun opp => c259 opp u11 u7 u8 u6 u3
  have u18 : ¬ P 160 := fun opp => c256 opp u11 u7 u8 u6 u3
  have u19 : ¬ P 158 := fun opp => c253 opp u11 u7 u8 u6 u3
  have u20 : ¬ P 156 := fun opp => c250 opp u11 u7 u8 u6 u3
  have u21 : ¬ P 106 := fun opp => c172 opp u10 arg1 u8 u5 u2
  have u22 : ¬ P 102 := fun opp => c166 opp u10 arg1 u8 u5 u2
  have u23 : ¬ P 114 := fun opp => c184 opp u10 arg1 u8 u5 u2
  have u24 : ¬ P 112 := fun opp => c181 opp u10 arg1 u8 u5 u2
  have u25 : ¬ P 111 := fun opp => c179 opp u10 arg1 u8 u5 u2
  have u26 : ¬ P 110 := fun opp => c178 opp u10 arg1 u8 u5 u2
  have u27 : ¬ P 108 := fun opp => c175 opp u10 arg1 u8 u5 u2
  have u28 : ¬ P 107 := fun opp => c173 opp u10 arg1 u8 u5 u2
  have u29 : ¬ P 104 := fun opp => c169 opp u10 arg1 u8 u5 u2
  have u30 : ¬ P 103 := fun opp => c167 opp u10 arg1 u8 u5 u2
  have u31 : ¬ P 100 := fun opp => c163 opp u10 arg1 u8 u5 u2
  have u32 : ¬ P 99 := fun opp => c161 opp u10 arg1 u8 u5 u2
  have u33 : ¬ P 98 := fun opp => c160 opp u10 arg1 u8 u5 u2
  have u34 : ¬ P 96 := fun opp => c157 opp u10 arg1 u8 u5 u2
  have u35 : ¬ P 95 := fun opp => c155 opp u10 arg1 u8 u5 u2
  have u36 : ¬ P 167 := fun opp => c1945 opp u6 u8
  have u37 : ¬ P 155 := fun opp => c1986 opp u8 u7
  have u38 : ¬ P 159 := fun opp => c1970 opp u8 u7
  have u39 : ¬ P 172 := fun opp => c1924 opp u3 u7
  have u40 : ¬ P 163 := fun opp => c1959 opp u6 u7
  have u41 : ¬ P 171 := fun opp => c1927 opp u6 u7
  have u42 : ¬ P 173 := fun opp => c2726 opp arg0 u3 u0
  have u43 : ¬ P 161 := fun opp => c2741 opp arg0 u0 u7
  have u44 : ¬ P 169 := fun opp => c1937 opp arg0 u0
  have u45 : ¬ P 165 := fun opp => c1952 opp arg0 u0
  have u46 : P 97 := Classical.byContradiction fun opp => c3084 arg0 opp u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u8 arg2
  have u47 : P 157 := Classical.byContradiction fun opp => c247 u37 u20 opp u19 u38 u18 u43 u17 u40 u16 u45 u15 u36 u14 u44 u13 u41 u39 u42 u12
  exact c1978 u47 u46 arg2

private theorem r3101 (P : Nat → Prop)
    (c1578 : C1578 P)
    (c1579 : C1579 P)
    (c61 : C61 P)
    : C3101 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20
  have u0 : ¬ P 45 := fun opp => c1578 arg0 opp arg20
  have u1 : ¬ P 37 := fun opp => c1579 arg0 opp arg19
  exact c61 arg17 arg12 u1 arg11 arg18 arg10 arg3 arg9 arg15 arg8 u0 arg7 arg13 arg6 arg1 arg5 arg16 arg14 arg2 arg4

private theorem r3102 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c3000 : C3000 P)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c2999 : C2999 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c3100 : C3100 P)
    (c3098 : C3098 P)
    (c19 : C19 P)
    (c1 : C1 P)
    (c2 : C2 P)
    (c91 : C91 P)
    (c85 : C85 P)
    (c82 : C82 P)
    (c79 : C79 P)
    (c76 : C76 P)
    (c73 : C73 P)
    (c70 : C70 P)
    (c67 : C67 P)
    (c64 : C64 P)
    (c2366 : C2366 P)
    (c3064 : C3064 P)
    (c2354 : C2354 P)
    (c2376 : C2376 P)
    (c2356 : C2356 P)
    (c2392 : C2392 P)
    (c2384 : C2384 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c4 : C4 P)
    (c10 : C10 P)
    (c172 : C172 P)
    (c166 : C166 P)
    (c184 : C184 P)
    (c181 : C181 P)
    (c179 : C179 P)
    (c178 : C178 P)
    (c175 : C175 P)
    (c173 : C173 P)
    (c169 : C169 P)
    (c167 : C167 P)
    (c163 : C163 P)
    (c161 : C161 P)
    (c160 : C160 P)
    (c157 : C157 P)
    (c155 : C155 P)
    (c15 : C15 P)
    (c28 : C28 P)
    (c5 : C5 P)
    (c46 : C46 P)
    (c209 : C209 P)
    (c203 : C203 P)
    (c206 : C206 P)
    (c215 : C215 P)
    (c200 : C200 P)
    (c197 : C197 P)
    (c194 : C194 P)
    (c191 : C191 P)
    (c188 : C188 P)
    (c43 : C43 P)
    (c11 : C11 P)
    (c23 : C23 P)
    (c153 : C153 P)
    (c147 : C147 P)
    (c144 : C144 P)
    (c141 : C141 P)
    (c138 : C138 P)
    (c135 : C135 P)
    (c132 : C132 P)
    (c129 : C129 P)
    (c126 : C126 P)
    (c17 : C17 P)
    (c240 : C240 P)
    (c237 : C237 P)
    (c234 : C234 P)
    (c228 : C228 P)
    (c222 : C222 P)
    (c246 : C246 P)
    (c243 : C243 P)
    (c231 : C231 P)
    (c229 : C229 P)
    (c225 : C225 P)
    (c223 : C223 P)
    (c219 : C219 P)
    (c217 : C217 P)
    (c2029 : C2029 P)
    (c2007 : C2007 P)
    (c2142 : C2142 P)
    (c2126 : C2126 P)
    (c2099 : C2099 P)
    (c2237 : C2237 P)
    (c2252 : C2252 P)
    (c2216 : C2216 P)
    (c2074 : C2074 P)
    (c2116 : C2116 P)
    (c2080 : C2080 P)
    (c2213 : C2213 P)
    (c2280 : C2280 P)
    (c2264 : C2264 P)
    (c27 : C27 P)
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
    (c1390 : C1390 P)
    (c1352 : C1352 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c35 : C35 P)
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
    (c3099 : C3099 P)
    (c784 : C784 P)
    (c1636 : C1636 P)
    (c2327 : C2327 P)
    (c2786 : C2786 P)
    (c2792 : C2792 P)
    (c1612 : C1612 P)
    (c2188 : C2188 P)
    (c3091 : C3091 P)
    (c123 : C123 P)
    (c830 : C830 P)
    (c1995 : C1995 P)
    (c2016 : C2016 P)
    (c2069 : C2069 P)
    (c2087 : C2087 P)
    (c2149 : C2149 P)
    (c2164 : C2164 P)
    (c2210 : C2210 P)
    (c154 : C154 P)
    (c2135 : C2135 P)
    (c3101 : C3101 P)
    (c371 : C371 P)
    (c2692 : C2692 P)
    (c185 : C185 P)
    (c772 : C772 P)
    (c1380 : C1380 P)
    (c1405 : C1405 P)
    (c2045 : C2045 P)
    (c2691 : C2691 P)
    (c464 : C464 P)
    (c216 : C216 P)
    (c2594 : C2594 P)
    : C3102 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u5 : ¬ P 311 := fun opp => c3011 opp
  have u6 : ¬ P 307 := fun opp => c3012 opp
  have u7 : ¬ P 69 := fun opp => c3100 opp arg3 arg4
  have u8 : P 0 := Classical.byContradiction fun opp => c3098 opp arg3 arg4
  have u9 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u10 : P 1 := Classical.byContradiction fun opp => c1 u8 opp
  have u11 : P 4 := Classical.byContradiction fun opp => c2 u10 opp
  have u12 : ¬ P 54 := fun opp => c91 opp u8 u10 u11 arg4 u9
  have u13 : ¬ P 50 := fun opp => c85 opp u8 u10 u11 arg4 u9
  have u14 : ¬ P 48 := fun opp => c82 opp u8 u10 u11 arg4 u9
  have u15 : ¬ P 46 := fun opp => c79 opp u8 u10 u11 arg4 u9
  have u16 : ¬ P 44 := fun opp => c76 opp u8 u10 u11 arg4 u9
  have u17 : ¬ P 42 := fun opp => c73 opp u8 u10 u11 arg4 u9
  have u18 : ¬ P 40 := fun opp => c70 opp u8 u10 u11 arg4 u9
  have u19 : ¬ P 38 := fun opp => c67 opp u8 u10 u11 arg4 u9
  have u20 : ¬ P 36 := fun opp => c64 opp u8 u10 u11 arg4 u9
  have u21 : ¬ P 47 := fun opp => c2366 opp arg4 u11
  have u22 : ¬ P 313 := fun opp => c3064 opp u11
  have u23 : ¬ P 52 := fun opp => c2354 opp u9 u10
  have u24 : ¬ P 43 := fun opp => c2376 opp arg4 u10
  have u25 : ¬ P 51 := fun opp => c2356 opp arg4 u10
  have u26 : ¬ P 35 := fun opp => c2392 opp u11 u10
  have u27 : ¬ P 39 := fun opp => c2384 opp u11 u10
  have u28 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u29 : P 23 := Classical.byContradiction fun opp => c42 u28 opp
  have u30 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u31 : P 13 := Classical.byContradiction fun opp => c22 u30 opp
  have u32 : P 5 := Classical.byContradiction fun opp => c4 arg3 opp
  have u33 : P 7 := Classical.byContradiction fun opp => c10 u32 opp
  have u34 : ¬ P 106 := fun opp => c172 opp u10 arg3 u33 u31 u29
  have u35 : ¬ P 102 := fun opp => c166 opp u10 arg3 u33 u31 u29
  have u36 : ¬ P 114 := fun opp => c184 opp u10 arg3 u33 u31 u29
  have u37 : ¬ P 112 := fun opp => c181 opp u10 arg3 u33 u31 u29
  have u38 : ¬ P 111 := fun opp => c179 opp u10 arg3 u33 u31 u29
  have u39 : ¬ P 110 := fun opp => c178 opp u10 arg3 u33 u31 u29
  have u40 : ¬ P 108 := fun opp => c175 opp u10 arg3 u33 u31 u29
  have u41 : ¬ P 107 := fun opp => c173 opp u10 arg3 u33 u31 u29
  have u42 : ¬ P 104 := fun opp => c169 opp u10 arg3 u33 u31 u29
  have u43 : ¬ P 103 := fun opp => c167 opp u10 arg3 u33 u31 u29
  have u44 : ¬ P 100 := fun opp => c163 opp u10 arg3 u33 u31 u29
  have u45 : ¬ P 99 := fun opp => c161 opp u10 arg3 u33 u31 u29
  have u46 : ¬ P 98 := fun opp => c160 opp u10 arg3 u33 u31 u29
  have u47 : ¬ P 96 := fun opp => c157 opp u10 arg3 u33 u31 u29
  have u48 : ¬ P 95 := fun opp => c155 opp u10 arg3 u33 u31 u29
  have u49 : P 8 := Classical.byContradiction fun opp => c15 u33 opp
  have u50 : P 14 := Classical.byContradiction fun opp => c28 u31 opp
  have u51 : P 3 := Classical.byContradiction fun opp => c5 arg3 opp
  have u52 : P 24 := Classical.byContradiction fun opp => c46 u29 opp
  have u53 : ¬ P 130 := fun opp => c209 opp u10 u51 u49 u50 u52
  have u54 : ¬ P 126 := fun opp => c203 opp u10 u51 u49 u50 u52
  have u55 : ¬ P 128 := fun opp => c206 opp u10 u51 u49 u50 u52
  have u56 : ¬ P 134 := fun opp => c215 opp u10 u51 u49 u50 u52
  have u57 : ¬ P 124 := fun opp => c200 opp u10 u51 u49 u50 u52
  have u58 : ¬ P 122 := fun opp => c197 opp u10 u51 u49 u50 u52
  have u59 : ¬ P 120 := fun opp => c194 opp u10 u51 u49 u50 u52
  have u60 : ¬ P 118 := fun opp => c191 opp u10 u51 u49 u50 u52
  have u61 : ¬ P 116 := fun opp => c188 opp u10 u51 u49 u50 u52
  have u62 : P 22 := Classical.byContradiction fun opp => c43 u28 opp
  have u63 : P 6 := Classical.byContradiction fun opp => c11 u32 opp
  have u64 : P 12 := Classical.byContradiction fun opp => c23 u30 opp
  have u65 : ¬ P 94 := fun opp => c153 opp u8 u51 u63 u64 u62
  have u66 : ¬ P 90 := fun opp => c147 opp u8 u51 u63 u64 u62
  have u67 : ¬ P 88 := fun opp => c144 opp u8 u51 u63 u64 u62
  have u68 : ¬ P 86 := fun opp => c141 opp u8 u51 u63 u64 u62
  have u69 : ¬ P 84 := fun opp => c138 opp u8 u51 u63 u64 u62
  have u70 : ¬ P 82 := fun opp => c135 opp u8 u51 u63 u64 u62
  have u71 : ¬ P 80 := fun opp => c132 opp u8 u51 u63 u64 u62
  have u72 : ¬ P 78 := fun opp => c129 opp u8 u51 u63 u64 u62
  have u73 : ¬ P 76 := fun opp => c126 opp u8 u51 u63 u64 u62
  have u74 : P 9 := Classical.byContradiction fun opp => c17 u49 opp
  have u75 : ¬ P 150 := fun opp => c240 opp arg3 u51 u74 u4 u1
  have u76 : ¬ P 148 := fun opp => c237 opp arg3 u51 u74 u4 u1
  have u77 : ¬ P 146 := fun opp => c234 opp arg3 u51 u74 u4 u1
  have u78 : ¬ P 142 := fun opp => c228 opp arg3 u51 u74 u4 u1
  have u79 : ¬ P 138 := fun opp => c222 opp arg3 u51 u74 u4 u1
  have u80 : ¬ P 154 := fun opp => c246 opp arg3 u51 u74 u4 u1
  have u81 : ¬ P 152 := fun opp => c243 opp arg3 u51 u74 u4 u1
  have u82 : ¬ P 144 := fun opp => c231 opp arg3 u51 u74 u4 u1
  have u83 : ¬ P 143 := fun opp => c229 opp arg3 u51 u74 u4 u1
  have u84 : ¬ P 140 := fun opp => c225 opp arg3 u51 u74 u4 u1
  have u85 : ¬ P 139 := fun opp => c223 opp arg3 u51 u74 u4 u1
  have u86 : ¬ P 136 := fun opp => c219 opp arg3 u51 u74 u4 u1
  have u87 : ¬ P 135 := fun opp => c217 opp arg3 u51 u74 u4 u1
  have u88 : ¬ P 147 := fun opp => c2029 opp u4 u74
  have u89 : ¬ P 151 := fun opp => c2007 opp u4 u74
  have u90 : ¬ P 115 := fun opp => c2142 opp u49 u51
  have u91 : ¬ P 119 := fun opp => c2126 opp u49 u51
  have u92 : ¬ P 127 := fun opp => c2099 opp u50 u49
  have u93 : ¬ P 87 := fun opp => c2237 opp u64 u63
  have u94 : ¬ P 83 := fun opp => c2252 opp u64 u51
  have u95 : ¬ P 91 := fun opp => c2216 opp u64 u51
  have u96 : ¬ P 132 := fun opp => c2074 opp u52 u51
  have u97 : ¬ P 123 := fun opp => c2116 opp u50 u51
  have u98 : ¬ P 131 := fun opp => c2080 opp u50 u51
  have u99 : ¬ P 92 := fun opp => c2213 opp u62 u51
  have u100 : ¬ P 75 := fun opp => c2280 opp u63 u51
  have u101 : ¬ P 79 := fun opp => c2264 opp u63 u51
  have u102 : P 16 := Classical.byContradiction fun opp => c27 u31 opp
  have u103 : P 26 := Classical.byContradiction fun opp => c45 u29 opp
  have u104 : P 30 := Classical.byContradiction fun opp => c50 u103 opp
  have u105 : ¬ P 250 := fun opp => c395 opp arg4 u30 u31 u102 u104
  have u106 : ¬ P 246 := fun opp => c389 opp arg4 u30 u31 u102 u104
  have u107 : ¬ P 242 := fun opp => c383 opp arg4 u30 u31 u102 u104
  have u108 : ¬ P 254 := fun opp => c401 opp arg4 u30 u31 u102 u104
  have u109 : ¬ P 238 := fun opp => c377 opp arg4 u30 u31 u102 u104
  have u110 : ¬ P 248 := fun opp => c392 opp arg4 u30 u31 u102 u104
  have u111 : ¬ P 244 := fun opp => c386 opp arg4 u30 u31 u102 u104
  have u112 : ¬ P 240 := fun opp => c380 opp arg4 u30 u31 u102 u104
  have u113 : ¬ P 236 := fun opp => c374 opp arg4 u30 u31 u102 u104
  have u114 : ¬ P 252 := fun opp => c1581 opp u104 u30
  have u115 : ¬ P 303 := fun opp => c1390 opp u3 u50
  have u116 : ¬ P 312 := fun opp => c1352 opp u0 u50
  have u117 : ¬ P 243 := fun opp => c1619 opp u102 u30
  have u118 : ¬ P 251 := fun opp => c1583 opp u102 u30
  have u119 : P 17 := Classical.byContradiction fun opp => c35 u102 opp
  have u120 : ¬ P 314 := fun opp => c494 opp u31 u50 u4 u3 u0
  have u121 : ¬ P 306 := fun opp => c482 opp u31 u50 u4 u3 u0
  have u122 : ¬ P 310 := fun opp => c488 opp u31 u50 u4 u3 u0
  have u123 : ¬ P 302 := fun opp => c476 opp u31 u50 u4 u3 u0
  have u124 : ¬ P 300 := fun opp => c473 opp u31 u50 u4 u3 u0
  have u125 : ¬ P 296 := fun opp => c467 opp u31 u50 u4 u3 u0
  have u126 : ¬ P 308 := fun opp => c485 opp u31 u50 u4 u3 u0
  have u127 : ¬ P 304 := fun opp => c479 opp u31 u50 u4 u3 u0
  have u128 : ¬ P 298 := fun opp => c470 opp u31 u50 u4 u3 u0
  have u129 : ¬ P 247 := fun opp => c1599 opp u102 u31
  have u130 : ¬ P 299 := fun opp => c471 opp u31 u50 u4 u3 u0
  have u131 : ¬ P 295 := fun opp => c465 opp u31 u50 u4 u3 u0
  have u132 : ¬ P 235 := fun opp => c1668 opp u31 u30
  have u133 : ¬ P 239 := fun opp => c1642 opp u31 u30
  have u134 : P 61 := Classical.byContradiction fun opp => c3099 u7 opp arg0 arg1 arg2 arg3 arg4
  have u135 : ¬ P 249 := fun opp => c784 opp u134
  have u136 : ¬ P 241 := fun opp => c1636 opp u134 u31
  have u137 : ¬ P 41 := fun opp => c2327 u134 opp u33
  have u138 : ¬ P 89 := fun opp => c2786 opp u134 u2 u32
  have u139 : ¬ P 85 := fun opp => c2792 opp u134 u4 arg3
  have u140 : ¬ P 245 := fun opp => c1612 opp u134 u9
  have u141 : ¬ P 101 := fun opp => c2188 opp u134 u9
  have u142 : ¬ P 105 := fun opp => c3091 u134 opp arg0 arg2 u8 u10 arg3 arg4
  have u143 : P 93 := Classical.byContradiction fun opp => c123 u100 u73 arg0 u72 u101 u71 arg2 u70 u94 u69 u139 u68 u93 u67 u138 u66 u95 u99 opp u65
  have u144 : ¬ P 53 := fun opp => c830 u143 opp
  have u145 : ¬ P 153 := fun opp => c1995 opp u143 u2
  have u146 : ¬ P 149 := fun opp => c2016 opp u143 u2
  have u147 : ¬ P 133 := fun opp => c2069 opp u143 u119
  have u148 : ¬ P 129 := fun opp => c2087 opp u143 u119
  have u149 : ¬ P 113 := fun opp => c2149 opp u143 u102
  have u150 : ¬ P 109 := fun opp => c2164 opp u143 u102
  have u151 : ¬ P 49 := fun opp => c2210 u143 opp u119
  have u152 : P 97 := Classical.byContradiction fun opp => c154 u48 u47 opp u46 u45 u44 u141 u35 u43 u42 u142 u34 u41 u40 u150 u39 u38 u37 u149 u36
  have u153 : ¬ P 117 := fun opp => c2135 opp u152 u74
  have u154 : ¬ P 253 := fun opp => c3101 opp u151 u144 u137 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u23 u24 u25 u26 u27 u33 u28
  have u155 : P 237 := Classical.byContradiction fun opp => c371 u132 u113 opp u109 u133 u112 u136 u107 u117 u111 u140 u106 u129 u110 u135 u105 u118 u114 u154 u108
  have u156 : ¬ P 125 := fun opp => c2692 u155 opp u143 u4
  have u157 : P 121 := Classical.byContradiction fun opp => c185 u90 u61 u153 u60 u91 u59 opp u58 u97 u57 u156 u54 u92 u55 u148 u53 u98 u96 u147 u56
  have u158 : ¬ P 309 := fun opp => c772 opp u157
  have u159 : ¬ P 305 := fun opp => c1380 opp u157 u3
  have u160 : ¬ P 301 := fun opp => c1405 opp u157 u4
  have u161 : ¬ P 141 := fun opp => c2045 opp u157 u29
  have u162 : ¬ P 137 := fun opp => c2691 u155 opp u157 u143
  have u163 : P 297 := Classical.byContradiction fun opp => c464 u131 u125 opp u128 u130 u124 u160 u123 u115 u127 u159 u121 u6 u126 u158 u122 u5 u116 u22 u120
  have u164 : P 145 := Classical.byContradiction fun opp => c216 u87 u86 u162 u79 u85 u84 u161 u78 u83 u82 opp u77 u88 u76 u146 u75 u89 u81 u145 u80
  exact c2594 u163 u164 u143 u102

private theorem r3103 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3037 : C3037 P)
    (c3100 : C3100 P)
    (c3098 : C3098 P)
    (c19 : C19 P)
    (c1 : C1 P)
    (c2 : C2 P)
    (c91 : C91 P)
    (c85 : C85 P)
    (c82 : C82 P)
    (c79 : C79 P)
    (c76 : C76 P)
    (c73 : C73 P)
    (c70 : C70 P)
    (c67 : C67 P)
    (c64 : C64 P)
    (c2366 : C2366 P)
    (c2354 : C2354 P)
    (c2376 : C2376 P)
    (c2356 : C2356 P)
    (c2392 : C2392 P)
    (c2384 : C2384 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c4 : C4 P)
    (c10 : C10 P)
    (c172 : C172 P)
    (c166 : C166 P)
    (c184 : C184 P)
    (c181 : C181 P)
    (c179 : C179 P)
    (c178 : C178 P)
    (c175 : C175 P)
    (c173 : C173 P)
    (c169 : C169 P)
    (c167 : C167 P)
    (c163 : C163 P)
    (c161 : C161 P)
    (c160 : C160 P)
    (c157 : C157 P)
    (c155 : C155 P)
    (c3093 : C3093 P)
    (c122 : C122 P)
    (c116 : C116 P)
    (c113 : C113 P)
    (c110 : C110 P)
    (c107 : C107 P)
    (c101 : C101 P)
    (c98 : C98 P)
    (c95 : C95 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c2309 : C2309 P)
    (c2348 : C2348 P)
    (c2332 : C2332 P)
    (c2322 : C2322 P)
    (c2293 : C2293 P)
    (c2291 : C2291 P)
    (c27 : C27 P)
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
    (c3102 : C3102 P)
    (c2649 : C2649 P)
    (c2781 : C2781 P)
    (c2799 : C2799 P)
    (c2800 : C2800 P)
    (c2877 : C2877 P)
    (c92 : C92 P)
    (c837 : C837 P)
    (c2150 : C2150 P)
    (c2165 : C2165 P)
    (c2288 : C2288 P)
    (c154 : C154 P)
    (c3101 : C3101 P)
    (c1610 : C1610 P)
    (c1631 : C1631 P)
    (c1661 : C1661 P)
    (c371 : C371 P)
    : C3103 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : ¬ P 62 := fun opp => c3037 opp
  have u2 : ¬ P 69 := fun opp => c3100 opp arg2 arg3
  have u3 : P 0 := Classical.byContradiction fun opp => c3098 opp arg2 arg3
  have u4 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u5 : P 1 := Classical.byContradiction fun opp => c1 u3 opp
  have u6 : P 4 := Classical.byContradiction fun opp => c2 u5 opp
  have u7 : ¬ P 54 := fun opp => c91 opp u3 u5 u6 arg3 u4
  have u8 : ¬ P 50 := fun opp => c85 opp u3 u5 u6 arg3 u4
  have u9 : ¬ P 48 := fun opp => c82 opp u3 u5 u6 arg3 u4
  have u10 : ¬ P 46 := fun opp => c79 opp u3 u5 u6 arg3 u4
  have u11 : ¬ P 44 := fun opp => c76 opp u3 u5 u6 arg3 u4
  have u12 : ¬ P 42 := fun opp => c73 opp u3 u5 u6 arg3 u4
  have u13 : ¬ P 40 := fun opp => c70 opp u3 u5 u6 arg3 u4
  have u14 : ¬ P 38 := fun opp => c67 opp u3 u5 u6 arg3 u4
  have u15 : ¬ P 36 := fun opp => c64 opp u3 u5 u6 arg3 u4
  have u16 : ¬ P 47 := fun opp => c2366 opp arg3 u6
  have u17 : ¬ P 52 := fun opp => c2354 opp u4 u5
  have u18 : ¬ P 43 := fun opp => c2376 opp arg3 u5
  have u19 : ¬ P 51 := fun opp => c2356 opp arg3 u5
  have u20 : ¬ P 35 := fun opp => c2392 opp u6 u5
  have u21 : ¬ P 39 := fun opp => c2384 opp u6 u5
  have u22 : P 21 := Classical.byContradiction fun opp => c41 u4 opp
  have u23 : P 23 := Classical.byContradiction fun opp => c42 u22 opp
  have u24 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u25 : P 13 := Classical.byContradiction fun opp => c22 u24 opp
  have u26 : P 5 := Classical.byContradiction fun opp => c4 arg2 opp
  have u27 : P 7 := Classical.byContradiction fun opp => c10 u26 opp
  have u28 : ¬ P 106 := fun opp => c172 opp u5 arg2 u27 u25 u23
  have u29 : ¬ P 102 := fun opp => c166 opp u5 arg2 u27 u25 u23
  have u30 : ¬ P 114 := fun opp => c184 opp u5 arg2 u27 u25 u23
  have u31 : ¬ P 112 := fun opp => c181 opp u5 arg2 u27 u25 u23
  have u32 : ¬ P 111 := fun opp => c179 opp u5 arg2 u27 u25 u23
  have u33 : ¬ P 110 := fun opp => c178 opp u5 arg2 u27 u25 u23
  have u34 : ¬ P 108 := fun opp => c175 opp u5 arg2 u27 u25 u23
  have u35 : ¬ P 107 := fun opp => c173 opp u5 arg2 u27 u25 u23
  have u36 : ¬ P 104 := fun opp => c169 opp u5 arg2 u27 u25 u23
  have u37 : ¬ P 103 := fun opp => c167 opp u5 arg2 u27 u25 u23
  have u38 : ¬ P 100 := fun opp => c163 opp u5 arg2 u27 u25 u23
  have u39 : ¬ P 99 := fun opp => c161 opp u5 arg2 u27 u25 u23
  have u40 : ¬ P 98 := fun opp => c160 opp u5 arg2 u27 u25 u23
  have u41 : ¬ P 96 := fun opp => c157 opp u5 arg2 u27 u25 u23
  have u42 : ¬ P 95 := fun opp => c155 opp u5 arg2 u27 u25 u23
  have u43 : ¬ P 65 := fun opp => c3093 opp u3 u5 arg2 arg3
  have u44 : ¬ P 74 := fun opp => c122 opp u3 arg2 u26 u24 u22
  have u45 : ¬ P 70 := fun opp => c116 opp u3 arg2 u26 u24 u22
  have u46 : ¬ P 68 := fun opp => c113 opp u3 arg2 u26 u24 u22
  have u47 : ¬ P 66 := fun opp => c110 opp u3 arg2 u26 u24 u22
  have u48 : ¬ P 64 := fun opp => c107 opp u3 arg2 u26 u24 u22
  have u49 : ¬ P 60 := fun opp => c101 opp u3 arg2 u26 u24 u22
  have u50 : ¬ P 58 := fun opp => c98 opp u3 arg2 u26 u24 u22
  have u51 : ¬ P 56 := fun opp => c95 opp u3 arg2 u26 u24 u22
  have u52 : P 8 := Classical.byContradiction fun opp => c15 u27 opp
  have u53 : P 9 := Classical.byContradiction fun opp => c17 u52 opp
  have u54 : ¬ P 67 := fun opp => c2309 opp u24 u26
  have u55 : ¬ P 55 := fun opp => c2348 opp u26 arg2
  have u56 : ¬ P 59 := fun opp => c2332 opp u26 arg2
  have u57 : ¬ P 63 := fun opp => c2322 opp u24 arg2
  have u58 : ¬ P 71 := fun opp => c2293 opp u24 arg2
  have u59 : ¬ P 72 := fun opp => c2291 opp u22 arg2
  have u60 : P 16 := Classical.byContradiction fun opp => c27 u25 opp
  have u61 : P 26 := Classical.byContradiction fun opp => c45 u23 opp
  have u62 : P 30 := Classical.byContradiction fun opp => c50 u61 opp
  have u63 : ¬ P 250 := fun opp => c395 opp arg3 u24 u25 u60 u62
  have u64 : ¬ P 246 := fun opp => c389 opp arg3 u24 u25 u60 u62
  have u65 : ¬ P 242 := fun opp => c383 opp arg3 u24 u25 u60 u62
  have u66 : ¬ P 254 := fun opp => c401 opp arg3 u24 u25 u60 u62
  have u67 : ¬ P 238 := fun opp => c377 opp arg3 u24 u25 u60 u62
  have u68 : ¬ P 248 := fun opp => c392 opp arg3 u24 u25 u60 u62
  have u69 : ¬ P 244 := fun opp => c386 opp arg3 u24 u25 u60 u62
  have u70 : ¬ P 240 := fun opp => c380 opp arg3 u24 u25 u60 u62
  have u71 : ¬ P 236 := fun opp => c374 opp arg3 u24 u25 u60 u62
  have u72 : ¬ P 252 := fun opp => c1581 opp u62 u24
  have u73 : ¬ P 243 := fun opp => c1619 opp u60 u24
  have u74 : ¬ P 251 := fun opp => c1583 opp u60 u24
  have u75 : ¬ P 247 := fun opp => c1599 opp u60 u25
  have u76 : ¬ P 235 := fun opp => c1668 opp u25 u24
  have u77 : ¬ P 239 := fun opp => c1642 opp u25 u24
  have u78 : P 77 := Classical.byContradiction fun opp => c3102 opp arg0 arg1 arg2 arg3
  have u79 : ¬ P 249 := fun opp => c2649 opp u78 u0 u27
  have u80 : ¬ P 97 := fun opp => c2781 opp u78 arg3 u53
  have u81 : ¬ P 61 := fun opp => c2799 u78 opp u53 u3
  have u82 : ¬ P 41 := fun opp => c2800 u78 opp u52 u3
  have u83 : ¬ P 101 := fun opp => c2877 opp u78 u4 u53 u3
  have u84 : P 73 := Classical.byContradiction fun opp => c92 u55 u51 arg0 u50 u56 u49 u81 u1 u57 u48 u43 u47 u54 u46 u2 u45 u58 u59 opp u44
  have u85 : ¬ P 53 := fun opp => c837 u84 opp
  have u86 : ¬ P 113 := fun opp => c2150 opp u84 u60
  have u87 : ¬ P 109 := fun opp => c2165 opp u84 u60
  have u88 : ¬ P 49 := fun opp => c2288 u84 opp u60
  have u89 : P 105 := Classical.byContradiction fun opp => c154 u42 u41 u80 u40 u39 u38 u83 u29 u37 u36 opp u28 u35 u34 u87 u33 u32 u31 u86 u30
  have u90 : ¬ P 253 := fun opp => c3101 opp u88 u85 u82 u7 u8 u9 u10 u11 u12 u13 u14 u15 u16 u17 u18 u19 u20 u21 u27 u22
  have u91 : ¬ P 245 := fun opp => c1610 opp u89 u4
  have u92 : ¬ P 241 := fun opp => c1631 opp u89 u4
  have u93 : ¬ P 237 := fun opp => c1661 opp u89 u84
  exact c371 u76 u71 u93 u67 u77 u70 u92 u65 u73 u69 u91 u64 u75 u68 u79 u63 u74 u72 u90 u66

private theorem r3104 (P : Nat → Prop)
    (c4 : C4 P)
    (c10 : C10 P)
    (c19 : C19 P)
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
    (c20 : C20 P)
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
    (c757 : C757 P)
    (c1192 : C1192 P)
    (c1594 : C1594 P)
    (c1206 : C1206 P)
    (c1151 : C1151 P)
    (c2643 : C2643 P)
    (c2670 : C2670 P)
    (c2660 : C2660 P)
    (c526 : C526 P)
    (c371 : C371 P)
    (c760 : C760 P)
    : C3104 P := by
  intro arg0 arg1 arg2
  have u0 : P 5 := Classical.byContradiction fun opp => c4 arg1 opp
  have u1 : P 7 := Classical.byContradiction fun opp => c10 u0 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : P 23 := Classical.byContradiction fun opp => c42 u3 opp
  have u5 : P 26 := Classical.byContradiction fun opp => c45 u4 opp
  have u6 : P 30 := Classical.byContradiction fun opp => c50 u5 opp
  have u7 : ¬ P 346 := fun opp => c544 opp u2 u3 u4 u5 u6
  have u8 : ¬ P 342 := fun opp => c538 opp u2 u3 u4 u5 u6
  have u9 : ¬ P 354 := fun opp => c556 opp u2 u3 u4 u5 u6
  have u10 : ¬ P 348 := fun opp => c547 opp u2 u3 u4 u5 u6
  have u11 : ¬ P 344 := fun opp => c541 opp u2 u3 u4 u5 u6
  have u12 : ¬ P 340 := fun opp => c535 opp u2 u3 u4 u5 u6
  have u13 : ¬ P 338 := fun opp => c532 opp u2 u3 u4 u5 u6
  have u14 : ¬ P 336 := fun opp => c529 opp u2 u3 u4 u5 u6
  have u15 : ¬ P 350 := fun opp => c550 opp u2 u3 u4 u5 u6
  have u16 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u17 : P 13 := Classical.byContradiction fun opp => c22 u16 opp
  have u18 : P 16 := Classical.byContradiction fun opp => c27 u17 opp
  have u19 : ¬ P 250 := fun opp => c395 opp arg2 u16 u17 u18 u6
  have u20 : ¬ P 246 := fun opp => c389 opp arg2 u16 u17 u18 u6
  have u21 : ¬ P 242 := fun opp => c383 opp arg2 u16 u17 u18 u6
  have u22 : ¬ P 254 := fun opp => c401 opp arg2 u16 u17 u18 u6
  have u23 : ¬ P 238 := fun opp => c377 opp arg2 u16 u17 u18 u6
  have u24 : ¬ P 248 := fun opp => c392 opp arg2 u16 u17 u18 u6
  have u25 : ¬ P 244 := fun opp => c386 opp arg2 u16 u17 u18 u6
  have u26 : ¬ P 240 := fun opp => c380 opp arg2 u16 u17 u18 u6
  have u27 : ¬ P 236 := fun opp => c374 opp arg2 u16 u17 u18 u6
  have u28 : ¬ P 252 := fun opp => c1581 opp u6 u16
  have u29 : ¬ P 352 := fun opp => c1156 opp u6 u3
  have u30 : ¬ P 343 := fun opp => c1197 opp u5 u3
  have u31 : ¬ P 351 := fun opp => c1158 opp u5 u3
  have u32 : ¬ P 243 := fun opp => c1619 opp u18 u16
  have u33 : ¬ P 251 := fun opp => c1583 opp u18 u16
  have u34 : ¬ P 347 := fun opp => c1178 opp u5 u4
  have u35 : ¬ P 335 := fun opp => c1222 opp u4 u3
  have u36 : ¬ P 339 := fun opp => c1211 opp u4 u3
  have u37 : ¬ P 247 := fun opp => c1599 opp u18 u17
  have u38 : ¬ P 235 := fun opp => c1668 opp u17 u16
  have u39 : ¬ P 239 := fun opp => c1642 opp u17 u16
  have u40 : ¬ P 349 := fun opp => c757 opp arg0
  have u41 : ¬ P 345 := fun opp => c1192 opp arg0 arg2
  have u42 : ¬ P 249 := fun opp => c1594 opp arg0 u1
  have u43 : ¬ P 341 := fun opp => c1206 opp arg0 u4
  have u44 : ¬ P 353 := fun opp => c1151 opp arg0 u6
  have u45 : ¬ P 253 := fun opp => c2643 opp arg0 u6 u1
  have u46 : ¬ P 241 := fun opp => c2670 opp arg0 u4 arg1
  have u47 : ¬ P 245 := fun opp => c2660 opp arg0 u5 u0
  have u48 : P 337 := Classical.byContradiction fun opp => c526 u35 u14 opp u13 u36 u12 u43 u8 u30 u11 u41 u7 u34 u10 u40 u15 u31 u29 u44 u9
  have u49 : P 237 := Classical.byContradiction fun opp => c371 u38 u27 opp u23 u39 u26 u46 u21 u32 u25 u47 u20 u37 u24 u42 u19 u33 u28 u45 u22
  exact c760 u48 u49

private theorem r3105 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3037 : C3037 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c28 : C28 P)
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
    (c1519 : C1519 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c4 : C4 P)
    (c2291 : C2291 P)
    (c2293 : C2293 P)
    (c2322 : C2322 P)
    (c2332 : C2332 P)
    (c2348 : C2348 P)
    (c10 : C10 P)
    (c2309 : C2309 P)
    (c15 : C15 P)
    (c17 : C17 P)
    (c3098 : C3098 P)
    (c1 : C1 P)
    (c95 : C95 P)
    (c98 : C98 P)
    (c101 : C101 P)
    (c107 : C107 P)
    (c110 : C110 P)
    (c113 : C113 P)
    (c116 : C116 P)
    (c122 : C122 P)
    (c3093 : C3093 P)
    (c2 : C2 P)
    (c155 : C155 P)
    (c157 : C157 P)
    (c160 : C160 P)
    (c161 : C161 P)
    (c163 : C163 P)
    (c167 : C167 P)
    (c169 : C169 P)
    (c173 : C173 P)
    (c175 : C175 P)
    (c178 : C178 P)
    (c179 : C179 P)
    (c181 : C181 P)
    (c184 : C184 P)
    (c166 : C166 P)
    (c172 : C172 P)
    (c2384 : C2384 P)
    (c2392 : C2392 P)
    (c2356 : C2356 P)
    (c2376 : C2376 P)
    (c2354 : C2354 P)
    (c2366 : C2366 P)
    (c64 : C64 P)
    (c67 : C67 P)
    (c70 : C70 P)
    (c73 : C73 P)
    (c76 : C76 P)
    (c79 : C79 P)
    (c82 : C82 P)
    (c85 : C85 P)
    (c91 : C91 P)
    (c3100 : C3100 P)
    (c3104 : C3104 P)
    (c3103 : C3103 P)
    (c780 : C780 P)
    (c1526 : C1526 P)
    (c1537 : C1537 P)
    (c1574 : C1574 P)
    (c1592 : C1592 P)
    (c2258 : C2258 P)
    (c2259 : C2259 P)
    (c2658 : C2658 P)
    (c2669 : C2669 P)
    (c2775 : C2775 P)
    (c371 : C371 P)
    (c92 : C92 P)
    (c2948 : C2948 P)
    (c1661 : C1661 P)
    (c837 : C837 P)
    (c2150 : C2150 P)
    (c2165 : C2165 P)
    (c2288 : C2288 P)
    (c402 : C402 P)
    (c154 : C154 P)
    (c1501 : C1501 P)
    (c2780 : C2780 P)
    (c61 : C61 P)
    : C3105 P := by
  intro arg0 arg1
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : ¬ P 62 := fun opp => c3037 opp
  have u2 : P 11 := Classical.byContradiction fun opp => c20 arg1 opp
  have u3 : P 13 := Classical.byContradiction fun opp => c22 u2 opp
  have u4 : P 16 := Classical.byContradiction fun opp => c27 u3 opp
  have u5 : P 17 := Classical.byContradiction fun opp => c35 u4 opp
  have u6 : P 12 := Classical.byContradiction fun opp => c23 u2 opp
  have u7 : P 14 := Classical.byContradiction fun opp => c28 u3 opp
  have u8 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u10 : P 23 := Classical.byContradiction fun opp => c42 u9 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u10 opp
  have u12 : P 30 := Classical.byContradiction fun opp => c50 u11 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c57 u12 opp
  have u14 : ¬ P 274 := fun opp => c432 opp arg1 u6 u7 u5 u13
  have u15 : ¬ P 270 := fun opp => c426 opp arg1 u6 u7 u5 u13
  have u16 : ¬ P 268 := fun opp => c423 opp arg1 u6 u7 u5 u13
  have u17 : ¬ P 266 := fun opp => c420 opp arg1 u6 u7 u5 u13
  have u18 : ¬ P 264 := fun opp => c417 opp arg1 u6 u7 u5 u13
  have u19 : ¬ P 262 := fun opp => c414 opp arg1 u6 u7 u5 u13
  have u20 : ¬ P 260 := fun opp => c411 opp arg1 u6 u7 u5 u13
  have u21 : ¬ P 258 := fun opp => c408 opp arg1 u6 u7 u5 u13
  have u22 : ¬ P 256 := fun opp => c405 opp arg1 u6 u7 u5 u13
  have u23 : ¬ P 272 := fun opp => c1503 opp u13 u6
  have u24 : ¬ P 250 := fun opp => c395 opp arg1 u2 u3 u4 u12
  have u25 : ¬ P 246 := fun opp => c389 opp arg1 u2 u3 u4 u12
  have u26 : ¬ P 242 := fun opp => c383 opp arg1 u2 u3 u4 u12
  have u27 : ¬ P 254 := fun opp => c401 opp arg1 u2 u3 u4 u12
  have u28 : ¬ P 238 := fun opp => c377 opp arg1 u2 u3 u4 u12
  have u29 : ¬ P 248 := fun opp => c392 opp arg1 u2 u3 u4 u12
  have u30 : ¬ P 244 := fun opp => c386 opp arg1 u2 u3 u4 u12
  have u31 : ¬ P 240 := fun opp => c380 opp arg1 u2 u3 u4 u12
  have u32 : ¬ P 236 := fun opp => c374 opp arg1 u2 u3 u4 u12
  have u33 : ¬ P 252 := fun opp => c1581 opp u12 u2
  have u34 : ¬ P 263 := fun opp => c1531 opp u5 u6
  have u35 : ¬ P 271 := fun opp => c1505 opp u5 u6
  have u36 : ¬ P 267 := fun opp => c1519 opp u5 u7
  have u37 : ¬ P 243 := fun opp => c1619 opp u4 u2
  have u38 : ¬ P 251 := fun opp => c1583 opp u4 u2
  have u39 : ¬ P 255 := fun opp => c1565 opp u7 u6
  have u40 : ¬ P 259 := fun opp => c1542 opp u7 u6
  have u41 : ¬ P 247 := fun opp => c1599 opp u4 u3
  have u42 : ¬ P 235 := fun opp => c1668 opp u3 u2
  have u43 : ¬ P 239 := fun opp => c1642 opp u3 u2
  have u44 : P 5 := Classical.byContradiction fun opp => c4 arg0 opp
  have u45 : ¬ P 72 := fun opp => c2291 opp u9 arg0
  have u46 : ¬ P 71 := fun opp => c2293 opp u2 arg0
  have u47 : ¬ P 63 := fun opp => c2322 opp u2 arg0
  have u48 : ¬ P 59 := fun opp => c2332 opp u44 arg0
  have u49 : ¬ P 55 := fun opp => c2348 opp u44 arg0
  have u50 : P 7 := Classical.byContradiction fun opp => c10 u44 opp
  have u51 : ¬ P 67 := fun opp => c2309 opp u2 u44
  have u52 : P 8 := Classical.byContradiction fun opp => c15 u50 opp
  have u53 : P 9 := Classical.byContradiction fun opp => c17 u52 opp
  have u54 : P 0 := Classical.byContradiction fun opp => c3098 opp arg0 arg1
  have u55 : P 1 := Classical.byContradiction fun opp => c1 u54 opp
  have u56 : ¬ P 56 := fun opp => c95 opp u54 arg0 u44 u2 u9
  have u57 : ¬ P 58 := fun opp => c98 opp u54 arg0 u44 u2 u9
  have u58 : ¬ P 60 := fun opp => c101 opp u54 arg0 u44 u2 u9
  have u59 : ¬ P 64 := fun opp => c107 opp u54 arg0 u44 u2 u9
  have u60 : ¬ P 66 := fun opp => c110 opp u54 arg0 u44 u2 u9
  have u61 : ¬ P 68 := fun opp => c113 opp u54 arg0 u44 u2 u9
  have u62 : ¬ P 70 := fun opp => c116 opp u54 arg0 u44 u2 u9
  have u63 : ¬ P 74 := fun opp => c122 opp u54 arg0 u44 u2 u9
  have u64 : ¬ P 65 := fun opp => c3093 opp u54 u55 arg0 arg1
  have u65 : P 4 := Classical.byContradiction fun opp => c2 u55 opp
  have u66 : ¬ P 95 := fun opp => c155 opp u55 arg0 u50 u3 u10
  have u67 : ¬ P 96 := fun opp => c157 opp u55 arg0 u50 u3 u10
  have u68 : ¬ P 98 := fun opp => c160 opp u55 arg0 u50 u3 u10
  have u69 : ¬ P 99 := fun opp => c161 opp u55 arg0 u50 u3 u10
  have u70 : ¬ P 100 := fun opp => c163 opp u55 arg0 u50 u3 u10
  have u71 : ¬ P 103 := fun opp => c167 opp u55 arg0 u50 u3 u10
  have u72 : ¬ P 104 := fun opp => c169 opp u55 arg0 u50 u3 u10
  have u73 : ¬ P 107 := fun opp => c173 opp u55 arg0 u50 u3 u10
  have u74 : ¬ P 108 := fun opp => c175 opp u55 arg0 u50 u3 u10
  have u75 : ¬ P 110 := fun opp => c178 opp u55 arg0 u50 u3 u10
  have u76 : ¬ P 111 := fun opp => c179 opp u55 arg0 u50 u3 u10
  have u77 : ¬ P 112 := fun opp => c181 opp u55 arg0 u50 u3 u10
  have u78 : ¬ P 114 := fun opp => c184 opp u55 arg0 u50 u3 u10
  have u79 : ¬ P 102 := fun opp => c166 opp u55 arg0 u50 u3 u10
  have u80 : ¬ P 106 := fun opp => c172 opp u55 arg0 u50 u3 u10
  have u81 : ¬ P 39 := fun opp => c2384 opp u65 u55
  have u82 : ¬ P 35 := fun opp => c2392 opp u65 u55
  have u83 : ¬ P 51 := fun opp => c2356 opp arg1 u55
  have u84 : ¬ P 43 := fun opp => c2376 opp arg1 u55
  have u85 : ¬ P 52 := fun opp => c2354 opp u8 u55
  have u86 : ¬ P 47 := fun opp => c2366 opp arg1 u65
  have u87 : ¬ P 36 := fun opp => c64 opp u54 u55 u65 arg1 u8
  have u88 : ¬ P 38 := fun opp => c67 opp u54 u55 u65 arg1 u8
  have u89 : ¬ P 40 := fun opp => c70 opp u54 u55 u65 arg1 u8
  have u90 : ¬ P 42 := fun opp => c73 opp u54 u55 u65 arg1 u8
  have u91 : ¬ P 44 := fun opp => c76 opp u54 u55 u65 arg1 u8
  have u92 : ¬ P 46 := fun opp => c79 opp u54 u55 u65 arg1 u8
  have u93 : ¬ P 48 := fun opp => c82 opp u54 u55 u65 arg1 u8
  have u94 : ¬ P 50 := fun opp => c85 opp u54 u55 u65 arg1 u8
  have u95 : ¬ P 54 := fun opp => c91 opp u54 u55 u65 arg1 u8
  have u96 : ¬ P 69 := fun opp => c3100 opp arg0 arg1
  have u97 : ¬ P 57 := fun opp => c3104 opp arg0 arg1
  have u98 : P 81 := Classical.byContradiction fun opp => c3103 u97 opp arg0 arg1
  have u99 : ¬ P 269 := fun opp => c780 opp u98
  have u100 : ¬ P 265 := fun opp => c1526 opp u98 u5
  have u101 : ¬ P 261 := fun opp => c1537 opp u98 u7
  have u102 : ¬ P 253 := fun opp => c1574 opp u98 u0
  have u103 : ¬ P 249 := fun opp => c1592 opp u98 u0
  have u104 : ¬ P 61 := fun opp => c2258 u98 opp u53
  have u105 : ¬ P 41 := fun opp => c2259 u98 opp u52
  have u106 : ¬ P 245 := fun opp => c2658 opp u98 u0 u4
  have u107 : ¬ P 241 := fun opp => c2669 opp u98 u0 u3
  have u108 : ¬ P 101 := fun opp => c2775 opp u98 u8 u53
  have u109 : P 237 := Classical.byContradiction fun opp => c371 u42 u32 opp u28 u43 u31 u107 u26 u37 u30 u106 u25 u41 u29 u103 u24 u38 u33 u102 u27
  have u110 : P 73 := Classical.byContradiction fun opp => c92 u49 u56 u97 u57 u48 u58 u104 u1 u47 u59 u64 u60 u51 u61 u96 u62 u46 u45 opp u63
  have u111 : ¬ P 257 := fun opp => c2948 u109 opp
  have u112 : ¬ P 105 := fun opp => c1661 u109 opp u110
  have u113 : ¬ P 53 := fun opp => c837 u110 opp
  have u114 : ¬ P 113 := fun opp => c2150 opp u110 u4
  have u115 : ¬ P 109 := fun opp => c2165 opp u110 u4
  have u116 : ¬ P 49 := fun opp => c2288 u110 opp u4
  have u117 : P 273 := Classical.byContradiction fun opp => c402 u39 u22 u111 u21 u40 u20 u101 u19 u34 u18 u100 u17 u36 u16 u99 u15 u35 u23 opp u14
  have u118 : P 97 := Classical.byContradiction fun opp => c154 u66 u67 opp u68 u69 u70 u108 u79 u71 u72 u112 u80 u73 u74 u115 u75 u76 u77 u114 u78
  have u119 : ¬ P 37 := fun opp => c1501 u117 opp u52
  have u120 : ¬ P 45 := fun opp => c2780 u118 u98 opp u53
  exact c61 u82 u87 u119 u88 u81 u89 u105 u90 u84 u91 u120 u92 u86 u93 u116 u94 u83 u85 u113 u95

private theorem r3106 (P : Nat → Prop)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1 : C1 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c2260 : C2260 P)
    (c2261 : C2261 P)
    : C3106 P := by
  intro arg0 arg1
  have u0 : ¬ P 2 := fun opp => c3105 opp arg1
  have u1 : ¬ P 1 := fun opp => c3 opp u0
  have u2 : ¬ P 0 := fun opp => c1 opp u1
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 22 := Classical.byContradiction fun opp => c43 u4 opp
  have u6 : P 3 := Classical.byContradiction fun opp => c2260 arg0 u5 opp
  exact c2261 arg0 u6 u2

private theorem r3107 (P : Nat → Prop)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c2094 : C2094 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c28 : C28 P)
    (c2099 : C2099 P)
    (c3106 : C3106 P)
    (c23 : C23 P)
    (c1 : C1 P)
    (c2246 : C2246 P)
    (c2242 : C2242 P)
    (c2229 : C2229 P)
    (c2223 : C2223 P)
    (c2108 : C2108 P)
    (c2105 : C2105 P)
    (c2089 : C2089 P)
    (c2085 : C2085 P)
    (c2066 : C2066 P)
    (c2206 : C2206 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
    (c43 : C43 P)
    (c6 : C6 P)
    (c2264 : C2264 P)
    (c2280 : C2280 P)
    (c2213 : C2213 P)
    (c2080 : C2080 P)
    (c2116 : C2116 P)
    (c2074 : C2074 P)
    (c2216 : C2216 P)
    (c2252 : C2252 P)
    (c2121 : C2121 P)
    (c2123 : C2123 P)
    (c2124 : C2124 P)
    (c2132 : C2132 P)
    (c2139 : C2139 P)
    (c2140 : C2140 P)
    (c2112 : C2112 P)
    (c2257 : C2257 P)
    (c2262 : C2262 P)
    (c2270 : C2270 P)
    (c2277 : C2277 P)
    (c2278 : C2278 P)
    (c2250 : C2250 P)
    (c2126 : C2126 P)
    (c2142 : C2142 P)
    (c2237 : C2237 P)
    (c2234 : C2234 P)
    (c123 : C123 P)
    (c185 : C185 P)
    (c2069 : C2069 P)
    : C3107 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 2 := fun opp => c3105 opp arg2
  have u1 : ¬ P 1 := fun opp => c3 opp u0
  have u2 : ¬ P 128 := fun opp => c2094 opp arg1 u1
  have u3 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u4 : P 13 := Classical.byContradiction fun opp => c22 u3 opp
  have u5 : P 14 := Classical.byContradiction fun opp => c28 u4 opp
  have u6 : ¬ P 127 := fun opp => c2099 opp u5 arg1
  have u7 : ¬ P 81 := fun opp => c3106 opp arg2
  have u8 : P 12 := Classical.byContradiction fun opp => c23 u3 opp
  have u9 : ¬ P 0 := fun opp => c1 opp u1
  have u10 : ¬ P 85 := fun opp => c2246 opp u8 u9
  have u11 : ¬ P 86 := fun opp => c2242 opp u8 u9
  have u12 : ¬ P 89 := fun opp => c2229 opp u8 u9
  have u13 : ¬ P 90 := fun opp => c2223 opp u8 u9
  have u14 : ¬ P 125 := fun opp => c2108 opp u5 u1
  have u15 : ¬ P 126 := fun opp => c2105 opp u5 u1
  have u16 : ¬ P 129 := fun opp => c2089 opp u5 u1
  have u17 : ¬ P 130 := fun opp => c2085 opp u5 u1
  have u18 : ¬ P 134 := fun opp => c2066 opp u4 u0
  have u19 : ¬ P 94 := fun opp => c2206 opp u3 u0
  have u20 : P 16 := Classical.byContradiction fun opp => c27 u4 opp
  have u21 : P 17 := Classical.byContradiction fun opp => c35 u20 opp
  have u22 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u23 : P 21 := Classical.byContradiction fun opp => c41 u22 opp
  have u24 : P 23 := Classical.byContradiction fun opp => c42 u23 opp
  have u25 : P 24 := Classical.byContradiction fun opp => c46 u24 opp
  have u26 : P 22 := Classical.byContradiction fun opp => c43 u23 opp
  have u27 : P 6 := Classical.byContradiction fun opp => c6 arg0 opp
  have u28 : ¬ P 79 := fun opp => c2264 opp u27 arg0
  have u29 : ¬ P 75 := fun opp => c2280 opp u27 arg0
  have u30 : ¬ P 92 := fun opp => c2213 opp u26 arg0
  have u31 : ¬ P 131 := fun opp => c2080 opp u5 arg0
  have u32 : ¬ P 123 := fun opp => c2116 opp u5 arg0
  have u33 : ¬ P 132 := fun opp => c2074 opp u25 arg0
  have u34 : ¬ P 91 := fun opp => c2216 opp u8 arg0
  have u35 : ¬ P 83 := fun opp => c2252 opp u8 arg0
  have u36 : ¬ P 122 := fun opp => c2121 opp arg0 u1
  have u37 : ¬ P 121 := fun opp => c2123 opp arg0 u1
  have u38 : ¬ P 120 := fun opp => c2124 opp arg0 u1
  have u39 : ¬ P 118 := fun opp => c2132 opp arg0 u1
  have u40 : ¬ P 117 := fun opp => c2139 opp arg0 u1
  have u41 : ¬ P 116 := fun opp => c2140 opp arg0 u1
  have u42 : ¬ P 124 := fun opp => c2112 opp arg0 u1
  have u43 : ¬ P 82 := fun opp => c2257 opp arg0 u9
  have u44 : ¬ P 80 := fun opp => c2262 opp arg0 u9
  have u45 : ¬ P 78 := fun opp => c2270 opp arg0 u9
  have u46 : ¬ P 77 := fun opp => c2277 opp arg0 u9
  have u47 : ¬ P 76 := fun opp => c2278 opp arg0 u9
  have u48 : ¬ P 84 := fun opp => c2250 opp arg0 u9
  have u49 : ¬ P 119 := fun opp => c2126 opp arg1 arg0
  have u50 : ¬ P 115 := fun opp => c2142 opp arg1 arg0
  have u51 : ¬ P 87 := fun opp => c2237 opp u8 u27
  have u52 : ¬ P 88 := fun opp => c2234 opp u27 u9
  have u53 : P 93 := Classical.byContradiction fun opp => c123 u29 u47 u46 u45 u28 u44 u7 u43 u35 u48 u10 u11 u51 u52 u12 u13 u34 u30 opp u19
  have u54 : P 133 := Classical.byContradiction fun opp => c185 u50 u41 u40 u39 u49 u38 u37 u36 u32 u42 u14 u15 u6 u2 u16 u17 u31 u33 opp u18
  exact c2069 u54 u53 u21

private theorem r3110 (P : Nat → Prop)
    (c2943 : C2943 P)
    (c3009 : C3009 P)
    (c3000 : C3000 P)
    (c3014 : C3014 P)
    (c877 : C877 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c46 : C46 P)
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
    (c45 : C45 P)
    (c43 : C43 P)
    (c999 : C999 P)
    (c1006 : C1006 P)
    (c3074 : C3074 P)
    (c3073 : C3073 P)
    (c3076 : C3076 P)
    (c619 : C619 P)
    : C3110 P := by
  intro arg0 arg1 arg2
  have u0 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u1 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u2 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u3 : ¬ P 407 := fun opp => c3014 opp
  have u4 : ¬ P 433 := fun opp => c877 opp arg1 u2
  have u5 : P 21 := Classical.byContradiction fun opp => c41 arg2 opp
  have u6 : P 23 := Classical.byContradiction fun opp => c42 u5 opp
  have u7 : P 24 := Classical.byContradiction fun opp => c46 u6 opp
  have u8 : ¬ P 403 := fun opp => c997 opp u1 u7
  have u9 : ¬ P 411 := fun opp => c976 opp u1 u7
  have u10 : ¬ P 412 := fun opp => c975 opp u0 u7
  have u11 : ¬ P 399 := fun opp => c626 opp u6 u7 u2 u1 u0
  have u12 : ¬ P 395 := fun opp => c620 opp u6 u7 u2 u1 u0
  have u13 : ¬ P 410 := fun opp => c643 opp u6 u7 u2 u1 u0
  have u14 : ¬ P 408 := fun opp => c640 opp u6 u7 u2 u1 u0
  have u15 : ¬ P 406 := fun opp => c637 opp u6 u7 u2 u1 u0
  have u16 : ¬ P 404 := fun opp => c634 opp u6 u7 u2 u1 u0
  have u17 : ¬ P 402 := fun opp => c631 opp u6 u7 u2 u1 u0
  have u18 : ¬ P 400 := fun opp => c628 opp u6 u7 u2 u1 u0
  have u19 : ¬ P 398 := fun opp => c625 opp u6 u7 u2 u1 u0
  have u20 : ¬ P 396 := fun opp => c622 opp u6 u7 u2 u1 u0
  have u21 : ¬ P 414 := fun opp => c649 opp u6 u7 u2 u1 u0
  have u22 : P 26 := Classical.byContradiction fun opp => c45 u6 opp
  have u23 : P 22 := Classical.byContradiction fun opp => c43 u5 opp
  have u24 : ¬ P 401 := fun opp => c999 opp arg0 u23
  have u25 : ¬ P 397 := fun opp => c1006 opp arg0 u23
  have u26 : ¬ P 413 := fun opp => c3074 opp arg1 u4 arg0 arg2
  have u27 : ¬ P 409 := fun opp => c3073 opp u4 arg0 u22
  have u28 : ¬ P 405 := fun opp => c3076 opp u4 arg0 arg2
  exact c619 u12 u20 u25 u19 u11 u18 u24 u17 u8 u16 u28 u15 u3 u14 u27 u13 u9 u10 u26 u21

private theorem r3113 (P : Nat → Prop)
    (c20 : C20 P)
    (c23 : C23 P)
    (c1256 : C1256 P)
    (c3062 : C3062 P)
    : C3113 P := by
  intro arg0 arg1 arg2
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u1 : P 12 := Classical.byContradiction fun opp => c23 u0 opp
  have u2 : ¬ P 265 := fun opp => c1256 arg0 opp u1
  exact c3062 arg0 arg1 u2 arg2

private theorem r3116 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c3003 : C3003 P)
    (c3001 : C3001 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c1770 : C1770 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c1810 : C1810 P)
    (c1794 : C1794 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c1758 : C1758 P)
    (c1741 : C1741 P)
    (c1735 : C1735 P)
    (c1301 : C1301 P)
    (c1302 : C1302 P)
    (c2553 : C2553 P)
    (c3054 : C3054 P)
    (c1757 : C1757 P)
    (c1773 : C1773 P)
    (c1765 : C1765 P)
    (c1786 : C1786 P)
    (c1799 : C1799 P)
    (c1779 : C1779 P)
    (c1792 : C1792 P)
    (c1808 : C1808 P)
    (c309 : C309 P)
    : C3116 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u4 : P 21 := Classical.byContradiction fun opp => c41 u3 opp
  have u5 : P 23 := Classical.byContradiction fun opp => c42 u4 opp
  have u6 : P 26 := Classical.byContradiction fun opp => c45 u5 opp
  have u7 : P 27 := Classical.byContradiction fun opp => c51 u6 opp
  have u8 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u7 opp
  have u9 : P 9 := Classical.byContradiction fun opp => c17 u8 opp
  have u10 : ¬ P 207 := fun opp => c1770 opp u2 u9
  have u11 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u11 opp
  have u13 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u14 : P 17 := Classical.byContradiction fun opp => c35 u13 opp
  have u15 : P 6 := Classical.byContradiction fun opp => c1827 arg1 u14 opp
  have u16 : ¬ P 195 := fun opp => c1810 opp u9 u15
  have u17 : ¬ P 199 := fun opp => c1794 opp u9 u15
  have u18 : ¬ P 203 := fun opp => c1783 opp u2 u15
  have u19 : ¬ P 211 := fun opp => c1752 opp u2 u15
  have u20 : ¬ P 212 := fun opp => c1747 opp u1 u15
  have u21 : ¬ P 209 := fun opp => c1758 opp arg1 u0
  have u22 : ¬ P 213 := fun opp => c1741 opp arg1 u0
  have u23 : ¬ P 214 := fun opp => c1735 opp arg1 u0
  have u24 : ¬ P 205 := fun opp => c1301 arg0 opp u6
  have u25 : ¬ P 201 := fun opp => c1302 arg0 opp u14
  have u26 : ¬ P 197 := fun opp => c2553 arg0 opp u7 u15
  have u27 : ¬ P 5 := fun opp => c3054 arg1 u26 u25 u24 opp
  have u28 : ¬ P 210 := fun opp => c1757 opp u9 u27
  have u29 : ¬ P 206 := fun opp => c1773 opp u2 u27
  have u30 : ¬ P 208 := fun opp => c1765 opp u9 u27
  have u31 : ¬ P 202 := fun opp => c1786 opp u9 u27
  have u32 : ¬ P 198 := fun opp => c1799 opp u9 u27
  have u33 : ¬ P 204 := fun opp => c1779 opp u15 u27
  have u34 : ¬ P 200 := fun opp => c1792 opp u15 u27
  have u35 : ¬ P 196 := fun opp => c1808 opp u15 u27
  exact c309 u16 u35 u26 u32 u17 u34 u25 u31 u18 u33 u24 u29 u10 u30 u21 u28 u19 u20 u22 u23

private theorem r3117 (P : Nat → Prop)
    (c3003 : C3003 P)
    (c3001 : C3001 P)
    (c1770 : C1770 P)
    (c1810 : C1810 P)
    (c1794 : C1794 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c1757 : C1757 P)
    (c1773 : C1773 P)
    (c1776 : C1776 P)
    (c1765 : C1765 P)
    (c1786 : C1786 P)
    (c1789 : C1789 P)
    (c1799 : C1799 P)
    (c1805 : C1805 P)
    (c1779 : C1779 P)
    (c1792 : C1792 P)
    (c1808 : C1808 P)
    (c309 : C309 P)
    : C3117 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5
  have u0 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : ¬ P 207 := fun opp => c1770 opp u1 arg1
  have u3 : ¬ P 195 := fun opp => c1810 opp arg1 arg2
  have u4 : ¬ P 199 := fun opp => c1794 opp arg1 arg2
  have u5 : ¬ P 203 := fun opp => c1783 opp u1 arg2
  have u6 : ¬ P 211 := fun opp => c1752 opp u1 arg2
  have u7 : ¬ P 212 := fun opp => c1747 opp u0 arg2
  have u8 : ¬ P 210 := fun opp => c1757 opp arg1 arg0
  have u9 : ¬ P 206 := fun opp => c1773 opp u1 arg0
  have u10 : ¬ P 205 := fun opp => c1776 opp u1 arg0
  have u11 : ¬ P 208 := fun opp => c1765 opp arg1 arg0
  have u12 : ¬ P 202 := fun opp => c1786 opp arg1 arg0
  have u13 : ¬ P 201 := fun opp => c1789 opp arg1 arg0
  have u14 : ¬ P 198 := fun opp => c1799 opp arg1 arg0
  have u15 : ¬ P 197 := fun opp => c1805 opp arg1 arg0
  have u16 : ¬ P 204 := fun opp => c1779 opp arg2 arg0
  have u17 : ¬ P 200 := fun opp => c1792 opp arg2 arg0
  have u18 : ¬ P 196 := fun opp => c1808 opp arg2 arg0
  exact c309 u3 u18 u15 u14 u4 u17 u13 u12 u5 u16 u10 u9 u2 u11 arg3 u8 u6 u7 arg4 arg5

private theorem r3119 (P : Nat → Prop)
    (c3005 : C3005 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c3117 : C3117 P)
    (c10 : C10 P)
    (c1945 : C1945 P)
    (c1986 : C1986 P)
    (c1970 : C1970 P)
    (c1924 : C1924 P)
    (c1959 : C1959 P)
    (c1927 : C1927 P)
    (c1823 : C1823 P)
    (c802 : C802 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1916 : C1916 P)
    (c1976 : C1976 P)
    (c1983 : C1983 P)
    (c1934 : C1934 P)
    (c1950 : C1950 P)
    (c1955 : C1955 P)
    (c1957 : C1957 P)
    (c1964 : C1964 P)
    (c1967 : C1967 P)
    (c1968 : C1968 P)
    (c1984 : C1984 P)
    (c1942 : C1942 P)
    (c247 : C247 P)
    : C3119 P := by
  intro arg0 arg1 arg2
  have u0 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u1 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u2 : P 13 := Classical.byContradiction fun opp => c22 u1 opp
  have u3 : P 16 := Classical.byContradiction fun opp => c27 u2 opp
  have u4 : ¬ P 214 := fun opp => c1735 opp arg1 u0
  have u5 : ¬ P 213 := fun opp => c1741 opp arg1 u0
  have u6 : ¬ P 209 := fun opp => c1758 opp arg1 u0
  have u7 : P 17 := Classical.byContradiction fun opp => c35 u3 opp
  have u8 : P 6 := Classical.byContradiction fun opp => c1827 arg1 u7 opp
  have u9 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u10 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u11 : P 23 := Classical.byContradiction fun opp => c42 u10 opp
  have u12 : P 26 := Classical.byContradiction fun opp => c45 u11 opp
  have u13 : P 27 := Classical.byContradiction fun opp => c51 u12 opp
  have u14 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u13 opp
  have u15 : P 9 := Classical.byContradiction fun opp => c17 u14 opp
  have u16 : P 5 := Classical.byContradiction fun opp => c3117 opp u15 u8 u6 u5 u4
  have u17 : P 7 := Classical.byContradiction fun opp => c10 u16 opp
  have u18 : ¬ P 167 := fun opp => c1945 opp u3 u17
  have u19 : ¬ P 155 := fun opp => c1986 opp u17 u16
  have u20 : ¬ P 159 := fun opp => c1970 opp u17 u16
  have u21 : ¬ P 172 := fun opp => c1924 opp u12 u16
  have u22 : ¬ P 163 := fun opp => c1959 opp u3 u16
  have u23 : ¬ P 171 := fun opp => c1927 opp u3 u16
  have u24 : ¬ P 169 := fun opp => c1823 arg1 opp u0
  have u25 : ¬ P 173 := fun opp => c802 arg1 opp
  have u26 : ¬ P 2 := fun opp => c3105 opp arg2
  have u27 : ¬ P 1 := fun opp => c3 opp u26
  have u28 : ¬ P 174 := fun opp => c1916 opp u9 u27
  have u29 : ¬ P 158 := fun opp => c1976 opp u16 arg0
  have u30 : ¬ P 157 := fun opp => c1983 opp u16 arg0
  have u31 : ¬ P 170 := fun opp => c1934 opp u3 arg0
  have u32 : ¬ P 166 := fun opp => c1950 opp u3 arg0
  have u33 : ¬ P 165 := fun opp => c1955 opp u3 arg0
  have u34 : ¬ P 164 := fun opp => c1957 opp u16 arg0
  have u35 : ¬ P 162 := fun opp => c1964 opp u16 arg0
  have u36 : ¬ P 161 := fun opp => c1967 opp u16 arg0
  have u37 : ¬ P 160 := fun opp => c1968 opp u16 arg0
  have u38 : ¬ P 156 := fun opp => c1984 opp u16 arg0
  have u39 : ¬ P 168 := fun opp => c1942 opp u17 arg0
  exact c247 u19 u38 u30 u29 u20 u37 u36 u35 u22 u34 u33 u32 u18 u39 u24 u31 u23 u21 u25 u28

private theorem r3120 (P : Nat → Prop)
    (c3000 : C3000 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c3107 : C3107 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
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
    (c895 : C895 P)
    (c2415 : C2415 P)
    (c2416 : C2416 P)
    (c893 : C893 P)
    (c402 : C402 P)
    : C3120 P := by
  intro arg0 arg1 arg2
  have u0 : P 25 := Classical.byContradiction fun opp => c3000 opp
  have u1 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u2 : P 21 := Classical.byContradiction fun opp => c41 u1 opp
  have u3 : P 23 := Classical.byContradiction fun opp => c42 u2 opp
  have u4 : P 26 := Classical.byContradiction fun opp => c45 u3 opp
  have u5 : P 27 := Classical.byContradiction fun opp => c51 u4 opp
  have u6 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u5 opp
  have u7 : ¬ P 3 := fun opp => c3107 opp u6 arg2
  have u8 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u9 : P 13 := Classical.byContradiction fun opp => c22 u8 opp
  have u10 : P 16 := Classical.byContradiction fun opp => c27 u9 opp
  have u11 : P 17 := Classical.byContradiction fun opp => c35 u10 opp
  have u12 : P 6 := Classical.byContradiction fun opp => c1827 arg1 u11 opp
  have u13 : P 22 := Classical.byContradiction fun opp => c43 u2 opp
  have u14 : ¬ P 273 := fun opp => c1494 opp arg1 u13
  have u15 : P 12 := Classical.byContradiction fun opp => c23 u8 opp
  have u16 : P 14 := Classical.byContradiction fun opp => c28 u9 opp
  have u17 : P 30 := Classical.byContradiction fun opp => c50 u4 opp
  have u18 : P 31 := Classical.byContradiction fun opp => c57 u17 opp
  have u19 : ¬ P 274 := fun opp => c432 opp arg2 u15 u16 u11 u18
  have u20 : ¬ P 270 := fun opp => c426 opp arg2 u15 u16 u11 u18
  have u21 : ¬ P 268 := fun opp => c423 opp arg2 u15 u16 u11 u18
  have u22 : ¬ P 266 := fun opp => c420 opp arg2 u15 u16 u11 u18
  have u23 : ¬ P 264 := fun opp => c417 opp arg2 u15 u16 u11 u18
  have u24 : ¬ P 262 := fun opp => c414 opp arg2 u15 u16 u11 u18
  have u25 : ¬ P 260 := fun opp => c411 opp arg2 u15 u16 u11 u18
  have u26 : ¬ P 258 := fun opp => c408 opp arg2 u15 u16 u11 u18
  have u27 : ¬ P 256 := fun opp => c405 opp arg2 u15 u16 u11 u18
  have u28 : ¬ P 272 := fun opp => c1503 opp u18 u15
  have u29 : ¬ P 263 := fun opp => c1531 opp u11 u15
  have u30 : ¬ P 271 := fun opp => c1505 opp u11 u15
  have u31 : ¬ P 267 := fun opp => c1519 opp u11 u16
  have u32 : ¬ P 255 := fun opp => c1565 opp u16 u15
  have u33 : ¬ P 259 := fun opp => c1542 opp u16 u15
  have u34 : ¬ P 257 := fun opp => c895 arg0 opp u0
  have u35 : ¬ P 269 := fun opp => c2415 arg0 opp u6 u7
  have u36 : ¬ P 265 := fun opp => c2416 arg0 opp u12 u7
  have u37 : ¬ P 261 := fun opp => c893 arg0 opp u7
  exact c402 u32 u27 u34 u26 u33 u25 u37 u24 u29 u23 u36 u22 u31 u21 u35 u20 u30 u28 u14 u19

private theorem r3121 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c3117 : C3117 P)
    (c3116 : C3116 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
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
    (c933 : C933 P)
    (c936 : C936 P)
    (c495 : C495 P)
    (c3054 : C3054 P)
    (c1278 : C1278 P)
    : C3121 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : ¬ P 331 := fun opp => c3006 opp
  have u4 : ¬ P 327 := fun opp => c3007 opp
  have u5 : ¬ P 214 := fun opp => c1735 opp arg3 u2
  have u6 : ¬ P 213 := fun opp => c1741 opp arg3 u2
  have u7 : ¬ P 209 := fun opp => c1758 opp arg3 u2
  have u8 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u9 : P 13 := Classical.byContradiction fun opp => c22 u8 opp
  have u10 : P 16 := Classical.byContradiction fun opp => c27 u9 opp
  have u11 : P 17 := Classical.byContradiction fun opp => c35 u10 opp
  have u12 : P 6 := Classical.byContradiction fun opp => c1827 arg3 u11 opp
  have u13 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u14 : P 21 := Classical.byContradiction fun opp => c41 u13 opp
  have u15 : P 23 := Classical.byContradiction fun opp => c42 u14 opp
  have u16 : P 26 := Classical.byContradiction fun opp => c45 u15 opp
  have u17 : P 27 := Classical.byContradiction fun opp => c51 u16 opp
  have u18 : P 8 := Classical.byContradiction fun opp => c1826 arg3 u17 opp
  have u19 : P 9 := Classical.byContradiction fun opp => c17 u18 opp
  have u20 : P 5 := Classical.byContradiction fun opp => c3117 opp u19 u12 u7 u6 u5
  have u21 : ¬ P 321 := fun opp => c3116 opp arg3 arg4
  have u22 : P 22 := Classical.byContradiction fun opp => c43 u14 opp
  have u23 : ¬ P 273 := fun opp => c1494 opp arg3 u22
  have u24 : ¬ P 329 := fun opp => c3113 opp u23 arg4
  have u25 : ¬ P 332 := fun opp => c1244 opp u1 u11
  have u26 : ¬ P 330 := fun opp => c519 opp u10 u11 u0 u2 u1
  have u27 : ¬ P 328 := fun opp => c516 opp u10 u11 u0 u2 u1
  have u28 : ¬ P 326 := fun opp => c513 opp u10 u11 u0 u2 u1
  have u29 : ¬ P 324 := fun opp => c510 opp u10 u11 u0 u2 u1
  have u30 : ¬ P 323 := fun opp => c508 opp u10 u11 u0 u2 u1
  have u31 : ¬ P 322 := fun opp => c507 opp u10 u11 u0 u2 u1
  have u32 : ¬ P 320 := fun opp => c504 opp u10 u11 u0 u2 u1
  have u33 : ¬ P 318 := fun opp => c501 opp u10 u11 u0 u2 u1
  have u34 : ¬ P 316 := fun opp => c498 opp u10 u11 u0 u2 u1
  have u35 : ¬ P 319 := fun opp => c502 opp u10 u11 u0 u2 u1
  have u36 : ¬ P 315 := fun opp => c496 opp u10 u11 u0 u2 u1
  have u37 : ¬ P 334 := fun opp => c525 opp u10 u11 u0 u2 u1
  have u38 : ¬ P 317 := fun opp => c933 arg0 opp u16
  have u39 : ¬ P 201 := fun opp => c936 arg0 opp arg3
  have u40 : P 325 := Classical.byContradiction fun opp => c495 u36 u34 u38 u33 u35 u32 u21 u31 u30 u29 opp u28 u4 u27 u24 u26 u3 u25 arg2 u37
  have u41 : P 205 := Classical.byContradiction fun opp => c3054 arg3 arg1 u39 opp u20
  exact c1278 u40 u41 u16

private theorem r3122 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c2944 : C2944 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3116 : C3116 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c20 : C20 P)
    (c22 : C22 P)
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
    (c42 : C42 P)
    (c45 : C45 P)
    (c1278 : C1278 P)
    (c1324 : C1324 P)
    (c495 : C495 P)
    : C3122 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : ¬ P 331 := fun opp => c3006 opp
  have u4 : ¬ P 327 := fun opp => c3007 opp
  have u5 : ¬ P 321 := fun opp => c3116 opp arg2 arg3
  have u6 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u7 : P 21 := Classical.byContradiction fun opp => c41 u6 opp
  have u8 : P 22 := Classical.byContradiction fun opp => c43 u7 opp
  have u9 : ¬ P 273 := fun opp => c1494 opp arg2 u8
  have u10 : ¬ P 329 := fun opp => c3113 opp u9 arg3
  have u11 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u12 : P 13 := Classical.byContradiction fun opp => c22 u11 opp
  have u13 : P 16 := Classical.byContradiction fun opp => c27 u12 opp
  have u14 : P 17 := Classical.byContradiction fun opp => c35 u13 opp
  have u15 : ¬ P 332 := fun opp => c1244 opp u2 u14
  have u16 : ¬ P 330 := fun opp => c519 opp u13 u14 u0 u1 u2
  have u17 : ¬ P 328 := fun opp => c516 opp u13 u14 u0 u1 u2
  have u18 : ¬ P 326 := fun opp => c513 opp u13 u14 u0 u1 u2
  have u19 : ¬ P 324 := fun opp => c510 opp u13 u14 u0 u1 u2
  have u20 : ¬ P 323 := fun opp => c508 opp u13 u14 u0 u1 u2
  have u21 : ¬ P 322 := fun opp => c507 opp u13 u14 u0 u1 u2
  have u22 : ¬ P 320 := fun opp => c504 opp u13 u14 u0 u1 u2
  have u23 : ¬ P 318 := fun opp => c501 opp u13 u14 u0 u1 u2
  have u24 : ¬ P 316 := fun opp => c498 opp u13 u14 u0 u1 u2
  have u25 : ¬ P 319 := fun opp => c502 opp u13 u14 u0 u1 u2
  have u26 : ¬ P 315 := fun opp => c496 opp u13 u14 u0 u1 u2
  have u27 : ¬ P 334 := fun opp => c525 opp u13 u14 u0 u1 u2
  have u28 : P 23 := Classical.byContradiction fun opp => c42 u7 opp
  have u29 : P 26 := Classical.byContradiction fun opp => c45 u28 opp
  have u30 : ¬ P 325 := fun opp => c1278 opp arg0 u29
  have u31 : ¬ P 317 := fun opp => c1324 opp arg0 arg2
  exact c495 u26 u24 u31 u23 u25 u22 u5 u21 u20 u19 u30 u18 u4 u17 u10 u16 u3 u15 arg1 u27

private theorem r3123 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3010 : C3010 P)
    (c762 : C762 P)
    (c3122 : C3122 P)
    (c3105 : C3105 P)
    (c879 : C879 P)
    (c3120 : C3120 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c3117 : C3117 P)
    (c333 : C333 P)
    (c327 : C327 P)
    (c321 : C321 P)
    (c315 : C315 P)
    (c330 : C330 P)
    (c324 : C324 P)
    (c318 : C318 P)
    (c312 : C312 P)
    (c3116 : C3116 P)
    (c1770 : C1770 P)
    (c1810 : C1810 P)
    (c1794 : C1794 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c3107 : C3107 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c882 : C882 P)
    (c1244 : C1244 P)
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
    (c3121 : C3121 P)
    (c309 : C309 P)
    (c766 : C766 P)
    (c917 : C917 P)
    (c495 : C495 P)
    (c650 : C650 P)
    (c732 : C732 P)
    : C3123 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : ¬ P 331 := fun opp => c3006 opp
  have u6 : ¬ P 327 := fun opp => c3007 opp
  have u7 : ¬ P 427 := fun opp => c3010 opp
  have u8 : ¬ P 333 := fun opp => c762 opp arg1
  have u9 : ¬ P 205 := fun opp => c3122 opp u8 arg2 arg3
  have u10 : ¬ P 2 := fun opp => c3105 opp arg3
  have u11 : ¬ P 433 := fun opp => c879 opp arg1 u10
  have u12 : ¬ P 429 := fun opp => c3120 opp arg2 arg3
  have u13 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u14 : P 13 := Classical.byContradiction fun opp => c22 u13 opp
  have u15 : P 16 := Classical.byContradiction fun opp => c27 u14 opp
  have u16 : P 17 := Classical.byContradiction fun opp => c35 u15 opp
  have u17 : P 6 := Classical.byContradiction fun opp => c1827 arg2 u16 opp
  have u18 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u19 : P 21 := Classical.byContradiction fun opp => c41 u18 opp
  have u20 : P 23 := Classical.byContradiction fun opp => c42 u19 opp
  have u21 : P 26 := Classical.byContradiction fun opp => c45 u20 opp
  have u22 : P 27 := Classical.byContradiction fun opp => c51 u21 opp
  have u23 : P 8 := Classical.byContradiction fun opp => c1826 arg2 u22 opp
  have u24 : P 9 := Classical.byContradiction fun opp => c17 u23 opp
  have u25 : ¬ P 214 := fun opp => c1735 opp arg2 u2
  have u26 : ¬ P 213 := fun opp => c1741 opp arg2 u2
  have u27 : ¬ P 209 := fun opp => c1758 opp arg2 u2
  have u28 : P 5 := Classical.byContradiction fun opp => c3117 opp u24 u17 u27 u26 u25
  have u29 : ¬ P 210 := fun opp => c333 opp u28 u17 u24 u3 u4
  have u30 : ¬ P 206 := fun opp => c327 opp u28 u17 u24 u3 u4
  have u31 : ¬ P 202 := fun opp => c321 opp u28 u17 u24 u3 u4
  have u32 : ¬ P 198 := fun opp => c315 opp u28 u17 u24 u3 u4
  have u33 : ¬ P 208 := fun opp => c330 opp u28 u17 u24 u3 u4
  have u34 : ¬ P 204 := fun opp => c324 opp u28 u17 u24 u3 u4
  have u35 : ¬ P 200 := fun opp => c318 opp u28 u17 u24 u3 u4
  have u36 : ¬ P 196 := fun opp => c312 opp u28 u17 u24 u3 u4
  have u37 : ¬ P 321 := fun opp => c3116 opp arg2 arg3
  have u38 : ¬ P 207 := fun opp => c1770 opp u3 u24
  have u39 : ¬ P 195 := fun opp => c1810 opp u24 u17
  have u40 : ¬ P 199 := fun opp => c1794 opp u24 u17
  have u41 : ¬ P 203 := fun opp => c1783 opp u3 u17
  have u42 : ¬ P 211 := fun opp => c1752 opp u3 u17
  have u43 : ¬ P 212 := fun opp => c1747 opp u4 u17
  have u44 : ¬ P 3 := fun opp => c3107 opp u23 arg3
  have u45 : P 22 := Classical.byContradiction fun opp => c43 u19 opp
  have u46 : ¬ P 273 := fun opp => c1494 opp arg2 u45
  have u47 : ¬ P 329 := fun opp => c3113 opp u46 arg3
  have u48 : ¬ P 432 := fun opp => c882 opp u1 u22
  have u49 : ¬ P 332 := fun opp => c1244 opp u1 u16
  have u50 : ¬ P 416 := fun opp => c653 opp u21 u22 u4 u0 u1
  have u51 : ¬ P 418 := fun opp => c656 opp u21 u22 u4 u0 u1
  have u52 : ¬ P 420 := fun opp => c659 opp u21 u22 u4 u0 u1
  have u53 : ¬ P 422 := fun opp => c662 opp u21 u22 u4 u0 u1
  have u54 : ¬ P 423 := fun opp => c663 opp u21 u22 u4 u0 u1
  have u55 : ¬ P 424 := fun opp => c665 opp u21 u22 u4 u0 u1
  have u56 : ¬ P 426 := fun opp => c668 opp u21 u22 u4 u0 u1
  have u57 : ¬ P 428 := fun opp => c671 opp u21 u22 u4 u0 u1
  have u58 : ¬ P 430 := fun opp => c674 opp u21 u22 u4 u0 u1
  have u59 : ¬ P 431 := fun opp => c675 opp u21 u22 u4 u0 u1
  have u60 : ¬ P 434 := fun opp => c680 opp u21 u22 u4 u0 u1
  have u61 : ¬ P 415 := fun opp => c651 opp u21 u22 u4 u0 u1
  have u62 : ¬ P 419 := fun opp => c657 opp u21 u22 u4 u0 u1
  have u63 : ¬ P 330 := fun opp => c519 opp u15 u16 u3 u2 u1
  have u64 : ¬ P 328 := fun opp => c516 opp u15 u16 u3 u2 u1
  have u65 : ¬ P 326 := fun opp => c513 opp u15 u16 u3 u2 u1
  have u66 : ¬ P 324 := fun opp => c510 opp u15 u16 u3 u2 u1
  have u67 : ¬ P 323 := fun opp => c508 opp u15 u16 u3 u2 u1
  have u68 : ¬ P 322 := fun opp => c507 opp u15 u16 u3 u2 u1
  have u69 : ¬ P 320 := fun opp => c504 opp u15 u16 u3 u2 u1
  have u70 : ¬ P 318 := fun opp => c501 opp u15 u16 u3 u2 u1
  have u71 : ¬ P 316 := fun opp => c498 opp u15 u16 u3 u2 u1
  have u72 : ¬ P 319 := fun opp => c502 opp u15 u16 u3 u2 u1
  have u73 : ¬ P 315 := fun opp => c496 opp u15 u16 u3 u2 u1
  have u74 : ¬ P 334 := fun opp => c525 opp u15 u16 u3 u2 u1
  have u75 : ¬ P 421 := fun opp => c3121 opp arg0 u8 arg2 arg3
  have u76 : P 201 := Classical.byContradiction fun opp => c309 u39 u36 arg0 u32 u40 u35 opp u31 u41 u34 u9 u30 u38 u33 u27 u29 u42 u43 u26 u25
  have u77 : ¬ P 325 := fun opp => c766 opp u76
  have u78 : ¬ P 425 := fun opp => c917 opp u76 u44
  have u79 : P 317 := Classical.byContradiction fun opp => c495 u73 u71 opp u70 u72 u69 u37 u68 u67 u66 u77 u65 u6 u64 u47 u63 u5 u49 u8 u74
  have u80 : P 417 := Classical.byContradiction fun opp => c650 u61 u50 opp u51 u62 u52 u75 u53 u54 u55 u78 u56 u7 u57 u12 u58 u59 u48 u11 u60
  exact c732 u80 u79

private theorem r3124 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3005 : C3005 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3010 : C3010 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3120 : C3120 P)
    (c3116 : C3116 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c3105 : C3105 P)
    (c882 : C882 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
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
    (c762 : C762 P)
    (c879 : C879 P)
    (c3123 : C3123 P)
    (c728 : C728 P)
    (c937 : C937 P)
    (c1279 : C1279 P)
    (c650 : C650 P)
    (c495 : C495 P)
    (c732 : C732 P)
    : C3124 P := by
  intro arg0 arg1 arg2
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u3 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u4 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u5 : ¬ P 427 := fun opp => c3010 opp
  have u6 : ¬ P 331 := fun opp => c3006 opp
  have u7 : ¬ P 327 := fun opp => c3007 opp
  have u8 : ¬ P 429 := fun opp => c3120 opp arg1 arg2
  have u9 : ¬ P 321 := fun opp => c3116 opp arg1 arg2
  have u10 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u11 : P 21 := Classical.byContradiction fun opp => c41 u10 opp
  have u12 : P 22 := Classical.byContradiction fun opp => c43 u11 opp
  have u13 : ¬ P 273 := fun opp => c1494 opp arg1 u12
  have u14 : ¬ P 329 := fun opp => c3113 opp u13 arg2
  have u15 : P 23 := Classical.byContradiction fun opp => c42 u11 opp
  have u16 : P 26 := Classical.byContradiction fun opp => c45 u15 opp
  have u17 : P 27 := Classical.byContradiction fun opp => c51 u16 opp
  have u18 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u17 opp
  have u19 : ¬ P 2 := fun opp => c3105 opp arg2
  have u20 : ¬ P 432 := fun opp => c882 opp u4 u17
  have u21 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u22 : P 13 := Classical.byContradiction fun opp => c22 u21 opp
  have u23 : P 16 := Classical.byContradiction fun opp => c27 u22 opp
  have u24 : P 17 := Classical.byContradiction fun opp => c35 u23 opp
  have u25 : ¬ P 332 := fun opp => c1244 opp u4 u24
  have u26 : ¬ P 416 := fun opp => c653 opp u16 u17 u2 u3 u4
  have u27 : ¬ P 418 := fun opp => c656 opp u16 u17 u2 u3 u4
  have u28 : ¬ P 420 := fun opp => c659 opp u16 u17 u2 u3 u4
  have u29 : ¬ P 422 := fun opp => c662 opp u16 u17 u2 u3 u4
  have u30 : ¬ P 423 := fun opp => c663 opp u16 u17 u2 u3 u4
  have u31 : ¬ P 424 := fun opp => c665 opp u16 u17 u2 u3 u4
  have u32 : ¬ P 426 := fun opp => c668 opp u16 u17 u2 u3 u4
  have u33 : ¬ P 428 := fun opp => c671 opp u16 u17 u2 u3 u4
  have u34 : ¬ P 430 := fun opp => c674 opp u16 u17 u2 u3 u4
  have u35 : ¬ P 431 := fun opp => c675 opp u16 u17 u2 u3 u4
  have u36 : ¬ P 434 := fun opp => c680 opp u16 u17 u2 u3 u4
  have u37 : ¬ P 415 := fun opp => c651 opp u16 u17 u2 u3 u4
  have u38 : ¬ P 419 := fun opp => c657 opp u16 u17 u2 u3 u4
  have u39 : ¬ P 330 := fun opp => c519 opp u23 u24 u0 u1 u4
  have u40 : ¬ P 328 := fun opp => c516 opp u23 u24 u0 u1 u4
  have u41 : ¬ P 326 := fun opp => c513 opp u23 u24 u0 u1 u4
  have u42 : ¬ P 324 := fun opp => c510 opp u23 u24 u0 u1 u4
  have u43 : ¬ P 323 := fun opp => c508 opp u23 u24 u0 u1 u4
  have u44 : ¬ P 322 := fun opp => c507 opp u23 u24 u0 u1 u4
  have u45 : ¬ P 320 := fun opp => c504 opp u23 u24 u0 u1 u4
  have u46 : ¬ P 318 := fun opp => c501 opp u23 u24 u0 u1 u4
  have u47 : ¬ P 316 := fun opp => c498 opp u23 u24 u0 u1 u4
  have u48 : ¬ P 319 := fun opp => c502 opp u23 u24 u0 u1 u4
  have u49 : ¬ P 315 := fun opp => c496 opp u23 u24 u0 u1 u4
  have u50 : ¬ P 334 := fun opp => c525 opp u23 u24 u0 u1 u4
  have u51 : ¬ P 333 := fun opp => c762 opp arg0
  have u52 : ¬ P 433 := fun opp => c879 opp arg0 u19
  have u53 : P 197 := Classical.byContradiction fun opp => c3123 opp arg0 arg1 arg2
  have u54 : ¬ P 425 := fun opp => c728 opp u53
  have u55 : ¬ P 421 := fun opp => c937 opp u53 u17
  have u56 : ¬ P 325 := fun opp => c1279 opp u53 u18
  have u57 : P 417 := Classical.byContradiction fun opp => c650 u37 u26 opp u27 u38 u28 u55 u29 u30 u31 u54 u32 u5 u33 u8 u34 u35 u20 u52 u36
  have u58 : P 317 := Classical.byContradiction fun opp => c495 u49 u47 opp u46 u48 u45 u9 u44 u43 u42 u56 u41 u7 u40 u14 u39 u6 u25 u51 u50
  exact c732 u57 u58

private theorem r3125 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3010 : C3010 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3105 : C3105 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c3117 : C3117 P)
    (c2831 : C2831 P)
    (c1240 : C1240 P)
    (c3120 : C3120 P)
    (c3116 : C3116 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c882 : C882 P)
    (c1244 : C1244 P)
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
    (c728 : C728 P)
    (c937 : C937 P)
    (c1279 : C1279 P)
    (c650 : C650 P)
    (c495 : C495 P)
    (c732 : C732 P)
    : C3125 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : ¬ P 427 := fun opp => c3010 opp
  have u6 : ¬ P 331 := fun opp => c3006 opp
  have u7 : ¬ P 327 := fun opp => c3007 opp
  have u8 : ¬ P 2 := fun opp => c3105 opp arg3
  have u9 : ¬ P 214 := fun opp => c1735 opp arg2 u4
  have u10 : ¬ P 213 := fun opp => c1741 opp arg2 u4
  have u11 : ¬ P 209 := fun opp => c1758 opp arg2 u4
  have u12 : P 11 := Classical.byContradiction fun opp => c20 arg3 opp
  have u13 : P 13 := Classical.byContradiction fun opp => c22 u12 opp
  have u14 : P 16 := Classical.byContradiction fun opp => c27 u13 opp
  have u15 : P 17 := Classical.byContradiction fun opp => c35 u14 opp
  have u16 : P 6 := Classical.byContradiction fun opp => c1827 arg2 u15 opp
  have u17 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u18 : P 21 := Classical.byContradiction fun opp => c41 u17 opp
  have u19 : P 23 := Classical.byContradiction fun opp => c42 u18 opp
  have u20 : P 26 := Classical.byContradiction fun opp => c45 u19 opp
  have u21 : P 27 := Classical.byContradiction fun opp => c51 u20 opp
  have u22 : P 8 := Classical.byContradiction fun opp => c1826 arg2 u21 opp
  have u23 : P 9 := Classical.byContradiction fun opp => c17 u22 opp
  have u24 : P 5 := Classical.byContradiction fun opp => c3117 opp u23 u16 u11 u10 u9
  have u25 : ¬ P 433 := fun opp => c2831 opp arg1 u17 u24 u8
  have u26 : ¬ P 333 := fun opp => c1240 opp arg1 u21
  have u27 : ¬ P 429 := fun opp => c3120 opp arg2 arg3
  have u28 : ¬ P 321 := fun opp => c3116 opp arg2 arg3
  have u29 : P 22 := Classical.byContradiction fun opp => c43 u18 opp
  have u30 : ¬ P 273 := fun opp => c1494 opp arg2 u29
  have u31 : ¬ P 329 := fun opp => c3113 opp u30 arg3
  have u32 : ¬ P 432 := fun opp => c882 opp u3 u21
  have u33 : ¬ P 332 := fun opp => c1244 opp u3 u15
  have u34 : ¬ P 416 := fun opp => c653 opp u20 u21 u1 u2 u3
  have u35 : ¬ P 418 := fun opp => c656 opp u20 u21 u1 u2 u3
  have u36 : ¬ P 420 := fun opp => c659 opp u20 u21 u1 u2 u3
  have u37 : ¬ P 422 := fun opp => c662 opp u20 u21 u1 u2 u3
  have u38 : ¬ P 423 := fun opp => c663 opp u20 u21 u1 u2 u3
  have u39 : ¬ P 424 := fun opp => c665 opp u20 u21 u1 u2 u3
  have u40 : ¬ P 426 := fun opp => c668 opp u20 u21 u1 u2 u3
  have u41 : ¬ P 428 := fun opp => c671 opp u20 u21 u1 u2 u3
  have u42 : ¬ P 430 := fun opp => c674 opp u20 u21 u1 u2 u3
  have u43 : ¬ P 431 := fun opp => c675 opp u20 u21 u1 u2 u3
  have u44 : ¬ P 434 := fun opp => c680 opp u20 u21 u1 u2 u3
  have u45 : ¬ P 415 := fun opp => c651 opp u20 u21 u1 u2 u3
  have u46 : ¬ P 419 := fun opp => c657 opp u20 u21 u1 u2 u3
  have u47 : ¬ P 330 := fun opp => c519 opp u14 u15 u0 u4 u3
  have u48 : ¬ P 328 := fun opp => c516 opp u14 u15 u0 u4 u3
  have u49 : ¬ P 326 := fun opp => c513 opp u14 u15 u0 u4 u3
  have u50 : ¬ P 324 := fun opp => c510 opp u14 u15 u0 u4 u3
  have u51 : ¬ P 323 := fun opp => c508 opp u14 u15 u0 u4 u3
  have u52 : ¬ P 322 := fun opp => c507 opp u14 u15 u0 u4 u3
  have u53 : ¬ P 320 := fun opp => c504 opp u14 u15 u0 u4 u3
  have u54 : ¬ P 318 := fun opp => c501 opp u14 u15 u0 u4 u3
  have u55 : ¬ P 316 := fun opp => c498 opp u14 u15 u0 u4 u3
  have u56 : ¬ P 319 := fun opp => c502 opp u14 u15 u0 u4 u3
  have u57 : ¬ P 315 := fun opp => c496 opp u14 u15 u0 u4 u3
  have u58 : ¬ P 334 := fun opp => c525 opp u14 u15 u0 u4 u3
  have u59 : ¬ P 425 := fun opp => c728 opp arg0
  have u60 : ¬ P 421 := fun opp => c937 opp arg0 u21
  have u61 : ¬ P 325 := fun opp => c1279 opp arg0 u22
  have u62 : P 417 := Classical.byContradiction fun opp => c650 u45 u34 opp u35 u46 u36 u60 u37 u38 u39 u59 u40 u5 u41 u27 u42 u43 u32 u25 u44
  have u63 : P 317 := Classical.byContradiction fun opp => c495 u57 u55 opp u54 u56 u53 u28 u52 u51 u50 u61 u49 u7 u48 u31 u47 u6 u33 u26 u58
  exact c732 u62 u63

private theorem r3126 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3010 : C3010 P)
    (c3120 : C3120 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c3117 : C3117 P)
    (c333 : C333 P)
    (c327 : C327 P)
    (c321 : C321 P)
    (c315 : C315 P)
    (c330 : C330 P)
    (c324 : C324 P)
    (c318 : C318 P)
    (c312 : C312 P)
    (c3116 : C3116 P)
    (c1770 : C1770 P)
    (c1810 : C1810 P)
    (c1794 : C1794 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c3107 : C3107 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c3105 : C3105 P)
    (c882 : C882 P)
    (c1244 : C1244 P)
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
    (c1240 : C1240 P)
    (c2831 : C2831 P)
    (c3122 : C3122 P)
    (c3125 : C3125 P)
    (c3121 : C3121 P)
    (c309 : C309 P)
    (c766 : C766 P)
    (c917 : C917 P)
    (c495 : C495 P)
    (c650 : C650 P)
    (c732 : C732 P)
    : C3126 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u4 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u5 : ¬ P 331 := fun opp => c3006 opp
  have u6 : ¬ P 327 := fun opp => c3007 opp
  have u7 : ¬ P 427 := fun opp => c3010 opp
  have u8 : ¬ P 429 := fun opp => c3120 opp arg1 arg2
  have u9 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u10 : P 13 := Classical.byContradiction fun opp => c22 u9 opp
  have u11 : P 16 := Classical.byContradiction fun opp => c27 u10 opp
  have u12 : P 17 := Classical.byContradiction fun opp => c35 u11 opp
  have u13 : P 6 := Classical.byContradiction fun opp => c1827 arg1 u12 opp
  have u14 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u15 : P 21 := Classical.byContradiction fun opp => c41 u14 opp
  have u16 : P 23 := Classical.byContradiction fun opp => c42 u15 opp
  have u17 : P 26 := Classical.byContradiction fun opp => c45 u16 opp
  have u18 : P 27 := Classical.byContradiction fun opp => c51 u17 opp
  have u19 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u18 opp
  have u20 : P 9 := Classical.byContradiction fun opp => c17 u19 opp
  have u21 : ¬ P 214 := fun opp => c1735 opp arg1 u2
  have u22 : ¬ P 213 := fun opp => c1741 opp arg1 u2
  have u23 : ¬ P 209 := fun opp => c1758 opp arg1 u2
  have u24 : P 5 := Classical.byContradiction fun opp => c3117 opp u20 u13 u23 u22 u21
  have u25 : ¬ P 210 := fun opp => c333 opp u24 u13 u20 u3 u4
  have u26 : ¬ P 206 := fun opp => c327 opp u24 u13 u20 u3 u4
  have u27 : ¬ P 202 := fun opp => c321 opp u24 u13 u20 u3 u4
  have u28 : ¬ P 198 := fun opp => c315 opp u24 u13 u20 u3 u4
  have u29 : ¬ P 208 := fun opp => c330 opp u24 u13 u20 u3 u4
  have u30 : ¬ P 204 := fun opp => c324 opp u24 u13 u20 u3 u4
  have u31 : ¬ P 200 := fun opp => c318 opp u24 u13 u20 u3 u4
  have u32 : ¬ P 196 := fun opp => c312 opp u24 u13 u20 u3 u4
  have u33 : ¬ P 321 := fun opp => c3116 opp arg1 arg2
  have u34 : ¬ P 207 := fun opp => c1770 opp u3 u20
  have u35 : ¬ P 195 := fun opp => c1810 opp u20 u13
  have u36 : ¬ P 199 := fun opp => c1794 opp u20 u13
  have u37 : ¬ P 203 := fun opp => c1783 opp u3 u13
  have u38 : ¬ P 211 := fun opp => c1752 opp u3 u13
  have u39 : ¬ P 212 := fun opp => c1747 opp u4 u13
  have u40 : ¬ P 3 := fun opp => c3107 opp u19 arg2
  have u41 : P 22 := Classical.byContradiction fun opp => c43 u15 opp
  have u42 : ¬ P 273 := fun opp => c1494 opp arg1 u41
  have u43 : ¬ P 329 := fun opp => c3113 opp u42 arg2
  have u44 : ¬ P 2 := fun opp => c3105 opp arg2
  have u45 : ¬ P 432 := fun opp => c882 opp u1 u18
  have u46 : ¬ P 332 := fun opp => c1244 opp u1 u12
  have u47 : ¬ P 416 := fun opp => c653 opp u17 u18 u4 u0 u1
  have u48 : ¬ P 418 := fun opp => c656 opp u17 u18 u4 u0 u1
  have u49 : ¬ P 420 := fun opp => c659 opp u17 u18 u4 u0 u1
  have u50 : ¬ P 422 := fun opp => c662 opp u17 u18 u4 u0 u1
  have u51 : ¬ P 423 := fun opp => c663 opp u17 u18 u4 u0 u1
  have u52 : ¬ P 424 := fun opp => c665 opp u17 u18 u4 u0 u1
  have u53 : ¬ P 426 := fun opp => c668 opp u17 u18 u4 u0 u1
  have u54 : ¬ P 428 := fun opp => c671 opp u17 u18 u4 u0 u1
  have u55 : ¬ P 430 := fun opp => c674 opp u17 u18 u4 u0 u1
  have u56 : ¬ P 431 := fun opp => c675 opp u17 u18 u4 u0 u1
  have u57 : ¬ P 434 := fun opp => c680 opp u17 u18 u4 u0 u1
  have u58 : ¬ P 415 := fun opp => c651 opp u17 u18 u4 u0 u1
  have u59 : ¬ P 419 := fun opp => c657 opp u17 u18 u4 u0 u1
  have u60 : ¬ P 330 := fun opp => c519 opp u11 u12 u3 u2 u1
  have u61 : ¬ P 328 := fun opp => c516 opp u11 u12 u3 u2 u1
  have u62 : ¬ P 326 := fun opp => c513 opp u11 u12 u3 u2 u1
  have u63 : ¬ P 324 := fun opp => c510 opp u11 u12 u3 u2 u1
  have u64 : ¬ P 323 := fun opp => c508 opp u11 u12 u3 u2 u1
  have u65 : ¬ P 322 := fun opp => c507 opp u11 u12 u3 u2 u1
  have u66 : ¬ P 320 := fun opp => c504 opp u11 u12 u3 u2 u1
  have u67 : ¬ P 318 := fun opp => c501 opp u11 u12 u3 u2 u1
  have u68 : ¬ P 316 := fun opp => c498 opp u11 u12 u3 u2 u1
  have u69 : ¬ P 319 := fun opp => c502 opp u11 u12 u3 u2 u1
  have u70 : ¬ P 315 := fun opp => c496 opp u11 u12 u3 u2 u1
  have u71 : ¬ P 334 := fun opp => c525 opp u11 u12 u3 u2 u1
  have u72 : ¬ P 333 := fun opp => c1240 opp arg0 u18
  have u73 : ¬ P 433 := fun opp => c2831 opp arg0 u14 u24 u44
  have u74 : ¬ P 205 := fun opp => c3122 opp u72 arg1 arg2
  have u75 : ¬ P 197 := fun opp => c3125 opp arg0 arg1 arg2
  have u76 : ¬ P 421 := fun opp => c3121 opp u75 u72 arg1 arg2
  have u77 : P 201 := Classical.byContradiction fun opp => c309 u35 u32 u75 u28 u36 u31 opp u27 u37 u30 u74 u26 u34 u29 u23 u25 u38 u39 u22 u21
  have u78 : ¬ P 325 := fun opp => c766 opp u77
  have u79 : ¬ P 425 := fun opp => c917 opp u77 u40
  have u80 : P 317 := Classical.byContradiction fun opp => c495 u70 u68 opp u67 u69 u66 u33 u65 u64 u63 u78 u62 u6 u61 u43 u60 u5 u46 u72 u71
  have u81 : P 417 := Classical.byContradiction fun opp => c650 u58 u47 opp u48 u59 u49 u76 u50 u51 u52 u79 u53 u7 u54 u8 u55 u56 u45 u73 u57
  exact c732 u81 u80

private theorem r3127 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3005 : C3005 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c3010 : C3010 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1826 : C1826 P)
    (c17 : C17 P)
    (c1823 : C1823 P)
    (c3124 : C3124 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c35 : C35 P)
    (c1827 : C1827 P)
    (c3117 : C3117 P)
    (c1927 : C1927 P)
    (c10 : C10 P)
    (c3119 : C3119 P)
    (c262 : C262 P)
    (c253 : C253 P)
    (c271 : C271 P)
    (c268 : C268 P)
    (c1945 : C1945 P)
    (c1959 : C1959 P)
    (c802 : C802 P)
    (c265 : C265 P)
    (c259 : C259 P)
    (c250 : C250 P)
    (c1986 : C1986 P)
    (c256 : C256 P)
    (c1970 : C1970 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1916 : C1916 P)
    (c1924 : C1924 P)
    (c3126 : C3126 P)
    (c247 : C247 P)
    (c1241 : C1241 P)
    (c3122 : C3122 P)
    (c724 : C724 P)
    (c3120 : C3120 P)
    (c333 : C333 P)
    (c327 : C327 P)
    (c321 : C321 P)
    (c315 : C315 P)
    (c330 : C330 P)
    (c324 : C324 P)
    (c318 : C318 P)
    (c312 : C312 P)
    (c3116 : C3116 P)
    (c1770 : C1770 P)
    (c1810 : C1810 P)
    (c1794 : C1794 P)
    (c1783 : C1783 P)
    (c1752 : C1752 P)
    (c1747 : C1747 P)
    (c3107 : C3107 P)
    (c43 : C43 P)
    (c1494 : C1494 P)
    (c3113 : C3113 P)
    (c882 : C882 P)
    (c1244 : C1244 P)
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
    (c3121 : C3121 P)
    (c309 : C309 P)
    (c766 : C766 P)
    (c917 : C917 P)
    (c495 : C495 P)
    (c650 : C650 P)
    (c732 : C732 P)
    : C3127 P := by
  intro arg0 arg1 arg2
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u2 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u3 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : ¬ P 331 := fun opp => c3006 opp
  have u6 : ¬ P 327 := fun opp => c3007 opp
  have u7 : ¬ P 427 := fun opp => c3010 opp
  have u8 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u9 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u10 : P 23 := Classical.byContradiction fun opp => c42 u9 opp
  have u11 : P 26 := Classical.byContradiction fun opp => c45 u10 opp
  have u12 : P 27 := Classical.byContradiction fun opp => c51 u11 opp
  have u13 : P 8 := Classical.byContradiction fun opp => c1826 arg1 u12 opp
  have u14 : P 9 := Classical.byContradiction fun opp => c17 u13 opp
  have u15 : ¬ P 169 := fun opp => c1823 arg1 opp u4
  have u16 : ¬ P 161 := fun opp => c3124 opp arg1 arg2
  have u17 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u18 : P 13 := Classical.byContradiction fun opp => c22 u17 opp
  have u19 : P 16 := Classical.byContradiction fun opp => c27 u18 opp
  have u20 : ¬ P 214 := fun opp => c1735 opp arg1 u4
  have u21 : ¬ P 213 := fun opp => c1741 opp arg1 u4
  have u22 : ¬ P 209 := fun opp => c1758 opp arg1 u4
  have u23 : P 17 := Classical.byContradiction fun opp => c35 u19 opp
  have u24 : P 6 := Classical.byContradiction fun opp => c1827 arg1 u23 opp
  have u25 : P 5 := Classical.byContradiction fun opp => c3117 opp u14 u24 u22 u21 u20
  have u26 : ¬ P 171 := fun opp => c1927 opp u19 u25
  have u27 : P 7 := Classical.byContradiction fun opp => c10 u25 opp
  have u28 : P 4 := Classical.byContradiction fun opp => c3119 opp arg1 arg2
  have u29 : ¬ P 164 := fun opp => c262 opp u28 u25 u27 u19 u11
  have u30 : ¬ P 158 := fun opp => c253 opp u28 u25 u27 u19 u11
  have u31 : ¬ P 170 := fun opp => c271 opp u28 u25 u27 u19 u11
  have u32 : ¬ P 168 := fun opp => c268 opp u28 u25 u27 u19 u11
  have u33 : ¬ P 167 := fun opp => c1945 opp u19 u27
  have u34 : ¬ P 163 := fun opp => c1959 opp u19 u25
  have u35 : ¬ P 173 := fun opp => c802 arg1 opp
  have u36 : ¬ P 166 := fun opp => c265 opp u28 u25 u27 u19 u11
  have u37 : ¬ P 162 := fun opp => c259 opp u28 u25 u27 u19 u11
  have u38 : ¬ P 156 := fun opp => c250 opp u28 u25 u27 u19 u11
  have u39 : ¬ P 155 := fun opp => c1986 opp u27 u25
  have u40 : ¬ P 160 := fun opp => c256 opp u28 u25 u27 u19 u11
  have u41 : ¬ P 159 := fun opp => c1970 opp u27 u25
  have u42 : ¬ P 2 := fun opp => c3105 opp arg2
  have u43 : ¬ P 1 := fun opp => c3 opp u42
  have u44 : ¬ P 174 := fun opp => c1916 opp u8 u43
  have u45 : ¬ P 172 := fun opp => c1924 opp u11 u25
  have u46 : ¬ P 165 := fun opp => c3126 opp arg1 arg2
  have u47 : P 157 := Classical.byContradiction fun opp => c247 u39 u38 opp u30 u41 u40 u16 u37 u34 u29 u46 u36 u33 u32 u15 u31 u26 u45 u35 u44
  have u48 : ¬ P 333 := fun opp => c1241 opp u47 u14
  have u49 : ¬ P 205 := fun opp => c3122 opp u48 arg1 arg2
  have u50 : ¬ P 433 := fun opp => c724 opp u47
  have u51 : ¬ P 429 := fun opp => c3120 opp arg1 arg2
  have u52 : ¬ P 210 := fun opp => c333 opp u25 u24 u14 u2 u3
  have u53 : ¬ P 206 := fun opp => c327 opp u25 u24 u14 u2 u3
  have u54 : ¬ P 202 := fun opp => c321 opp u25 u24 u14 u2 u3
  have u55 : ¬ P 198 := fun opp => c315 opp u25 u24 u14 u2 u3
  have u56 : ¬ P 208 := fun opp => c330 opp u25 u24 u14 u2 u3
  have u57 : ¬ P 204 := fun opp => c324 opp u25 u24 u14 u2 u3
  have u58 : ¬ P 200 := fun opp => c318 opp u25 u24 u14 u2 u3
  have u59 : ¬ P 196 := fun opp => c312 opp u25 u24 u14 u2 u3
  have u60 : ¬ P 321 := fun opp => c3116 opp arg1 arg2
  have u61 : ¬ P 207 := fun opp => c1770 opp u2 u14
  have u62 : ¬ P 195 := fun opp => c1810 opp u14 u24
  have u63 : ¬ P 199 := fun opp => c1794 opp u14 u24
  have u64 : ¬ P 203 := fun opp => c1783 opp u2 u24
  have u65 : ¬ P 211 := fun opp => c1752 opp u2 u24
  have u66 : ¬ P 212 := fun opp => c1747 opp u3 u24
  have u67 : ¬ P 3 := fun opp => c3107 opp u13 arg2
  have u68 : P 22 := Classical.byContradiction fun opp => c43 u9 opp
  have u69 : ¬ P 273 := fun opp => c1494 opp arg1 u68
  have u70 : ¬ P 329 := fun opp => c3113 opp u69 arg2
  have u71 : ¬ P 432 := fun opp => c882 opp u1 u12
  have u72 : ¬ P 332 := fun opp => c1244 opp u1 u23
  have u73 : ¬ P 416 := fun opp => c653 opp u11 u12 u3 u0 u1
  have u74 : ¬ P 418 := fun opp => c656 opp u11 u12 u3 u0 u1
  have u75 : ¬ P 420 := fun opp => c659 opp u11 u12 u3 u0 u1
  have u76 : ¬ P 422 := fun opp => c662 opp u11 u12 u3 u0 u1
  have u77 : ¬ P 423 := fun opp => c663 opp u11 u12 u3 u0 u1
  have u78 : ¬ P 424 := fun opp => c665 opp u11 u12 u3 u0 u1
  have u79 : ¬ P 426 := fun opp => c668 opp u11 u12 u3 u0 u1
  have u80 : ¬ P 428 := fun opp => c671 opp u11 u12 u3 u0 u1
  have u81 : ¬ P 430 := fun opp => c674 opp u11 u12 u3 u0 u1
  have u82 : ¬ P 431 := fun opp => c675 opp u11 u12 u3 u0 u1
  have u83 : ¬ P 434 := fun opp => c680 opp u11 u12 u3 u0 u1
  have u84 : ¬ P 415 := fun opp => c651 opp u11 u12 u3 u0 u1
  have u85 : ¬ P 419 := fun opp => c657 opp u11 u12 u3 u0 u1
  have u86 : ¬ P 330 := fun opp => c519 opp u19 u23 u2 u4 u1
  have u87 : ¬ P 328 := fun opp => c516 opp u19 u23 u2 u4 u1
  have u88 : ¬ P 326 := fun opp => c513 opp u19 u23 u2 u4 u1
  have u89 : ¬ P 324 := fun opp => c510 opp u19 u23 u2 u4 u1
  have u90 : ¬ P 323 := fun opp => c508 opp u19 u23 u2 u4 u1
  have u91 : ¬ P 322 := fun opp => c507 opp u19 u23 u2 u4 u1
  have u92 : ¬ P 320 := fun opp => c504 opp u19 u23 u2 u4 u1
  have u93 : ¬ P 318 := fun opp => c501 opp u19 u23 u2 u4 u1
  have u94 : ¬ P 316 := fun opp => c498 opp u19 u23 u2 u4 u1
  have u95 : ¬ P 319 := fun opp => c502 opp u19 u23 u2 u4 u1
  have u96 : ¬ P 315 := fun opp => c496 opp u19 u23 u2 u4 u1
  have u97 : ¬ P 334 := fun opp => c525 opp u19 u23 u2 u4 u1
  have u98 : ¬ P 421 := fun opp => c3121 opp arg0 u48 arg1 arg2
  have u99 : P 201 := Classical.byContradiction fun opp => c309 u62 u59 arg0 u55 u63 u58 opp u54 u64 u57 u49 u53 u61 u56 u22 u52 u65 u66 u21 u20
  have u100 : ¬ P 325 := fun opp => c766 opp u99
  have u101 : ¬ P 425 := fun opp => c917 opp u99 u67
  have u102 : P 317 := Classical.byContradiction fun opp => c495 u96 u94 opp u93 u95 u92 u60 u91 u90 u89 u100 u88 u6 u87 u70 u86 u5 u72 u48 u97
  have u103 : P 417 := Classical.byContradiction fun opp => c650 u84 u73 opp u74 u85 u75 u98 u76 u77 u78 u101 u79 u7 u80 u51 u81 u82 u71 u50 u83
  exact c732 u103 u102

private theorem r3128 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c3003 : C3003 P)
    (c3009 : C3009 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c3010 : C3010 P)
    (c3006 : C3006 P)
    (c3007 : C3007 P)
    (c19 : C19 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1916 : C1916 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c882 : C882 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c1244 : C1244 P)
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
    (c43 : C43 P)
    (c802 : C802 P)
    (c1494 : C1494 P)
    (c1735 : C1735 P)
    (c1741 : C1741 P)
    (c1758 : C1758 P)
    (c1823 : C1823 P)
    (c1826 : C1826 P)
    (c1827 : C1827 P)
    (c3113 : C3113 P)
    (c17 : C17 P)
    (c3116 : C3116 P)
    (c3117 : C3117 P)
    (c10 : C10 P)
    (c1927 : C1927 P)
    (c1959 : C1959 P)
    (c1924 : C1924 P)
    (c1970 : C1970 P)
    (c1986 : C1986 P)
    (c1945 : C1945 P)
    (c3119 : C3119 P)
    (c253 : C253 P)
    (c250 : C250 P)
    (c256 : C256 P)
    (c259 : C259 P)
    (c262 : C262 P)
    (c265 : C265 P)
    (c268 : C268 P)
    (c271 : C271 P)
    (c3120 : C3120 P)
    (c3124 : C3124 P)
    (c3126 : C3126 P)
    (c247 : C247 P)
    (c724 : C724 P)
    (c1241 : C1241 P)
    (c3127 : C3127 P)
    (c728 : C728 P)
    (c937 : C937 P)
    (c1279 : C1279 P)
    (c650 : C650 P)
    (c495 : C495 P)
    (c732 : C732 P)
    : C3128 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 28 := Classical.byContradiction fun opp => c3003 opp
  have u2 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u3 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u4 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u5 : ¬ P 427 := fun opp => c3010 opp
  have u6 : ¬ P 331 := fun opp => c3006 opp
  have u7 : ¬ P 327 := fun opp => c3007 opp
  have u8 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u9 : ¬ P 2 := fun opp => c3105 opp arg1
  have u10 : ¬ P 1 := fun opp => c3 opp u9
  have u11 : ¬ P 174 := fun opp => c1916 opp u8 u10
  have u12 : P 21 := Classical.byContradiction fun opp => c41 u8 opp
  have u13 : P 23 := Classical.byContradiction fun opp => c42 u12 opp
  have u14 : P 26 := Classical.byContradiction fun opp => c45 u13 opp
  have u15 : P 27 := Classical.byContradiction fun opp => c51 u14 opp
  have u16 : ¬ P 432 := fun opp => c882 opp u3 u15
  have u17 : P 11 := Classical.byContradiction fun opp => c20 arg1 opp
  have u18 : P 13 := Classical.byContradiction fun opp => c22 u17 opp
  have u19 : P 16 := Classical.byContradiction fun opp => c27 u18 opp
  have u20 : P 17 := Classical.byContradiction fun opp => c35 u19 opp
  have u21 : ¬ P 332 := fun opp => c1244 opp u3 u20
  have u22 : ¬ P 416 := fun opp => c653 opp u14 u15 u1 u2 u3
  have u23 : ¬ P 418 := fun opp => c656 opp u14 u15 u1 u2 u3
  have u24 : ¬ P 420 := fun opp => c659 opp u14 u15 u1 u2 u3
  have u25 : ¬ P 422 := fun opp => c662 opp u14 u15 u1 u2 u3
  have u26 : ¬ P 423 := fun opp => c663 opp u14 u15 u1 u2 u3
  have u27 : ¬ P 424 := fun opp => c665 opp u14 u15 u1 u2 u3
  have u28 : ¬ P 426 := fun opp => c668 opp u14 u15 u1 u2 u3
  have u29 : ¬ P 428 := fun opp => c671 opp u14 u15 u1 u2 u3
  have u30 : ¬ P 430 := fun opp => c674 opp u14 u15 u1 u2 u3
  have u31 : ¬ P 431 := fun opp => c675 opp u14 u15 u1 u2 u3
  have u32 : ¬ P 434 := fun opp => c680 opp u14 u15 u1 u2 u3
  have u33 : ¬ P 415 := fun opp => c651 opp u14 u15 u1 u2 u3
  have u34 : ¬ P 419 := fun opp => c657 opp u14 u15 u1 u2 u3
  have u35 : ¬ P 330 := fun opp => c519 opp u19 u20 u0 u4 u3
  have u36 : ¬ P 328 := fun opp => c516 opp u19 u20 u0 u4 u3
  have u37 : ¬ P 326 := fun opp => c513 opp u19 u20 u0 u4 u3
  have u38 : ¬ P 324 := fun opp => c510 opp u19 u20 u0 u4 u3
  have u39 : ¬ P 323 := fun opp => c508 opp u19 u20 u0 u4 u3
  have u40 : ¬ P 322 := fun opp => c507 opp u19 u20 u0 u4 u3
  have u41 : ¬ P 320 := fun opp => c504 opp u19 u20 u0 u4 u3
  have u42 : ¬ P 318 := fun opp => c501 opp u19 u20 u0 u4 u3
  have u43 : ¬ P 316 := fun opp => c498 opp u19 u20 u0 u4 u3
  have u44 : ¬ P 319 := fun opp => c502 opp u19 u20 u0 u4 u3
  have u45 : ¬ P 315 := fun opp => c496 opp u19 u20 u0 u4 u3
  have u46 : ¬ P 334 := fun opp => c525 opp u19 u20 u0 u4 u3
  have u47 : P 22 := Classical.byContradiction fun opp => c43 u12 opp
  have u48 : ¬ P 173 := fun opp => c802 arg0 opp
  have u49 : ¬ P 273 := fun opp => c1494 opp arg0 u47
  have u50 : ¬ P 214 := fun opp => c1735 opp arg0 u4
  have u51 : ¬ P 213 := fun opp => c1741 opp arg0 u4
  have u52 : ¬ P 209 := fun opp => c1758 opp arg0 u4
  have u53 : ¬ P 169 := fun opp => c1823 arg0 opp u4
  have u54 : P 8 := Classical.byContradiction fun opp => c1826 arg0 u15 opp
  have u55 : P 6 := Classical.byContradiction fun opp => c1827 arg0 u20 opp
  have u56 : ¬ P 329 := fun opp => c3113 opp u49 arg1
  have u57 : P 9 := Classical.byContradiction fun opp => c17 u54 opp
  have u58 : ¬ P 321 := fun opp => c3116 opp arg0 arg1
  have u59 : P 5 := Classical.byContradiction fun opp => c3117 opp u57 u55 u52 u51 u50
  have u60 : P 7 := Classical.byContradiction fun opp => c10 u59 opp
  have u61 : ¬ P 171 := fun opp => c1927 opp u19 u59
  have u62 : ¬ P 163 := fun opp => c1959 opp u19 u59
  have u63 : ¬ P 172 := fun opp => c1924 opp u14 u59
  have u64 : ¬ P 159 := fun opp => c1970 opp u60 u59
  have u65 : ¬ P 155 := fun opp => c1986 opp u60 u59
  have u66 : ¬ P 167 := fun opp => c1945 opp u19 u60
  have u67 : P 4 := Classical.byContradiction fun opp => c3119 opp arg0 arg1
  have u68 : ¬ P 158 := fun opp => c253 opp u67 u59 u60 u19 u14
  have u69 : ¬ P 156 := fun opp => c250 opp u67 u59 u60 u19 u14
  have u70 : ¬ P 160 := fun opp => c256 opp u67 u59 u60 u19 u14
  have u71 : ¬ P 162 := fun opp => c259 opp u67 u59 u60 u19 u14
  have u72 : ¬ P 164 := fun opp => c262 opp u67 u59 u60 u19 u14
  have u73 : ¬ P 166 := fun opp => c265 opp u67 u59 u60 u19 u14
  have u74 : ¬ P 168 := fun opp => c268 opp u67 u59 u60 u19 u14
  have u75 : ¬ P 170 := fun opp => c271 opp u67 u59 u60 u19 u14
  have u76 : ¬ P 429 := fun opp => c3120 opp arg0 arg1
  have u77 : ¬ P 161 := fun opp => c3124 opp arg0 arg1
  have u78 : ¬ P 165 := fun opp => c3126 opp arg0 arg1
  have u79 : P 157 := Classical.byContradiction fun opp => c247 u65 u69 opp u68 u64 u70 u77 u71 u62 u72 u78 u73 u66 u74 u53 u75 u61 u63 u48 u11
  have u80 : ¬ P 433 := fun opp => c724 opp u79
  have u81 : ¬ P 333 := fun opp => c1241 opp u79 u57
  have u82 : P 197 := Classical.byContradiction fun opp => c3127 opp arg0 arg1
  have u83 : ¬ P 425 := fun opp => c728 opp u82
  have u84 : ¬ P 421 := fun opp => c937 opp u82 u15
  have u85 : ¬ P 325 := fun opp => c1279 opp u82 u54
  have u86 : P 417 := Classical.byContradiction fun opp => c650 u33 u22 opp u23 u34 u24 u84 u25 u26 u27 u83 u28 u5 u29 u76 u30 u31 u16 u80 u32
  have u87 : P 317 := Classical.byContradiction fun opp => c495 u45 u43 opp u42 u44 u41 u58 u40 u39 u38 u85 u37 u7 u36 u56 u35 u6 u21 u81 u46
  exact c732 u86 u87

private theorem r3130 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c2943 : C2943 P)
    (c3005 : C3005 P)
    (c3011 : C3011 P)
    (c3012 : C3012 P)
    (c20 : C20 P)
    (c23 : C23 P)
    (c1321 : C1321 P)
    (c1319 : C1319 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c57 : C57 P)
    (c22 : C22 P)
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
    (c2453 : C2453 P)
    (c2454 : C2454 P)
    (c464 : C464 P)
    : C3130 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 33 := Classical.byContradiction fun opp => c2943 opp
  have u2 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u3 : ¬ P 311 := fun opp => c3011 opp
  have u4 : ¬ P 307 := fun opp => c3012 opp
  have u5 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u6 : P 12 := Classical.byContradiction fun opp => c23 u5 opp
  have u7 : ¬ P 297 := fun opp => c1321 arg2 opp u6
  have u8 : ¬ P 301 := fun opp => c1319 arg2 opp u6
  have u9 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u10 : P 21 := Classical.byContradiction fun opp => c41 u9 opp
  have u11 : P 23 := Classical.byContradiction fun opp => c42 u10 opp
  have u12 : P 26 := Classical.byContradiction fun opp => c45 u11 opp
  have u13 : P 30 := Classical.byContradiction fun opp => c50 u12 opp
  have u14 : P 31 := Classical.byContradiction fun opp => c57 u13 opp
  have u15 : P 13 := Classical.byContradiction fun opp => c22 u5 opp
  have u16 : P 14 := Classical.byContradiction fun opp => c28 u15 opp
  have u17 : ¬ P 303 := fun opp => c1390 opp u2 u16
  have u18 : ¬ P 312 := fun opp => c1352 opp u1 u16
  have u19 : ¬ P 314 := fun opp => c494 opp u15 u16 u0 u2 u1
  have u20 : ¬ P 306 := fun opp => c482 opp u15 u16 u0 u2 u1
  have u21 : ¬ P 310 := fun opp => c488 opp u15 u16 u0 u2 u1
  have u22 : ¬ P 302 := fun opp => c476 opp u15 u16 u0 u2 u1
  have u23 : ¬ P 300 := fun opp => c473 opp u15 u16 u0 u2 u1
  have u24 : ¬ P 296 := fun opp => c467 opp u15 u16 u0 u2 u1
  have u25 : ¬ P 308 := fun opp => c485 opp u15 u16 u0 u2 u1
  have u26 : ¬ P 304 := fun opp => c479 opp u15 u16 u0 u2 u1
  have u27 : ¬ P 298 := fun opp => c470 opp u15 u16 u0 u2 u1
  have u28 : ¬ P 299 := fun opp => c471 opp u15 u16 u0 u2 u1
  have u29 : ¬ P 295 := fun opp => c465 opp u15 u16 u0 u2 u1
  have u30 : ¬ P 309 := fun opp => c2453 arg0 arg2 opp arg3
  have u31 : ¬ P 313 := fun opp => c2454 arg0 opp u14 arg3
  exact c464 u29 u24 u7 u27 u28 u23 u8 u22 u17 u26 arg1 u20 u4 u25 u30 u21 u3 u18 u31 u19

private theorem r3132 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c17 : C17 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c1116 : C1116 P)
    (c1132 : C1132 P)
    (c3113 : C3113 P)
    (c3045 : C3045 P)
    (c1077 : C1077 P)
    : C3132 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 9 := Classical.byContradiction fun opp => c17 arg2 opp
  have u2 : P 20 := Classical.byContradiction fun opp => c19 arg3 opp
  have u3 : P 21 := Classical.byContradiction fun opp => c41 u2 opp
  have u4 : ¬ P 361 := fun opp => c1116 opp arg0 u1
  have u5 : ¬ P 357 := fun opp => c1132 opp arg0 u0
  have u6 : P 273 := Classical.byContradiction fun opp => c3113 arg0 opp arg3
  have u7 : P 373 := Classical.byContradiction fun opp => c3045 arg1 opp u4 u5 u2 u3
  exact c1077 u7 u6 arg2

private theorem r3133 (P : Nat → Prop)
    (c3001 : C3001 P)
    (c2999 : C2999 P)
    (c2944 : C2944 P)
    (c3005 : C3005 P)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c23 : C23 P)
    (c28 : C28 P)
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
    (c1519 : C1519 P)
    (c1619 : C1619 P)
    (c1583 : C1583 P)
    (c1565 : C1565 P)
    (c1542 : C1542 P)
    (c1599 : C1599 P)
    (c1668 : C1668 P)
    (c1642 : C1642 P)
    (c761 : C761 P)
    (c1231 : C1231 P)
    (c1233 : C1233 P)
    (c1234 : C1234 P)
    (c1236 : C1236 P)
    (c2538 : C2538 P)
    (c2539 : C2539 P)
    (c371 : C371 P)
    (c776 : C776 P)
    (c1511 : C1511 P)
    (c402 : C402 P)
    : C3133 P := by
  intro arg0 arg1
  have u0 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u1 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u2 : P 34 := Classical.byContradiction fun opp => c2944 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : P 11 := Classical.byContradiction fun opp => c20 arg1 opp
  have u5 : P 13 := Classical.byContradiction fun opp => c22 u4 opp
  have u6 : P 16 := Classical.byContradiction fun opp => c27 u5 opp
  have u7 : P 17 := Classical.byContradiction fun opp => c35 u6 opp
  have u8 : P 12 := Classical.byContradiction fun opp => c23 u4 opp
  have u9 : P 14 := Classical.byContradiction fun opp => c28 u5 opp
  have u10 : P 20 := Classical.byContradiction fun opp => c19 arg1 opp
  have u11 : P 21 := Classical.byContradiction fun opp => c41 u10 opp
  have u12 : P 23 := Classical.byContradiction fun opp => c42 u11 opp
  have u13 : P 26 := Classical.byContradiction fun opp => c45 u12 opp
  have u14 : P 30 := Classical.byContradiction fun opp => c50 u13 opp
  have u15 : P 31 := Classical.byContradiction fun opp => c57 u14 opp
  have u16 : ¬ P 274 := fun opp => c432 opp arg1 u8 u9 u7 u15
  have u17 : ¬ P 270 := fun opp => c426 opp arg1 u8 u9 u7 u15
  have u18 : ¬ P 268 := fun opp => c423 opp arg1 u8 u9 u7 u15
  have u19 : ¬ P 266 := fun opp => c420 opp arg1 u8 u9 u7 u15
  have u20 : ¬ P 264 := fun opp => c417 opp arg1 u8 u9 u7 u15
  have u21 : ¬ P 262 := fun opp => c414 opp arg1 u8 u9 u7 u15
  have u22 : ¬ P 260 := fun opp => c411 opp arg1 u8 u9 u7 u15
  have u23 : ¬ P 258 := fun opp => c408 opp arg1 u8 u9 u7 u15
  have u24 : ¬ P 256 := fun opp => c405 opp arg1 u8 u9 u7 u15
  have u25 : ¬ P 272 := fun opp => c1503 opp u15 u8
  have u26 : ¬ P 250 := fun opp => c395 opp arg1 u4 u5 u6 u14
  have u27 : ¬ P 246 := fun opp => c389 opp arg1 u4 u5 u6 u14
  have u28 : ¬ P 242 := fun opp => c383 opp arg1 u4 u5 u6 u14
  have u29 : ¬ P 254 := fun opp => c401 opp arg1 u4 u5 u6 u14
  have u30 : ¬ P 238 := fun opp => c377 opp arg1 u4 u5 u6 u14
  have u31 : ¬ P 248 := fun opp => c392 opp arg1 u4 u5 u6 u14
  have u32 : ¬ P 244 := fun opp => c386 opp arg1 u4 u5 u6 u14
  have u33 : ¬ P 240 := fun opp => c380 opp arg1 u4 u5 u6 u14
  have u34 : ¬ P 236 := fun opp => c374 opp arg1 u4 u5 u6 u14
  have u35 : ¬ P 252 := fun opp => c1581 opp u14 u4
  have u36 : ¬ P 263 := fun opp => c1531 opp u7 u8
  have u37 : ¬ P 271 := fun opp => c1505 opp u7 u8
  have u38 : ¬ P 267 := fun opp => c1519 opp u7 u9
  have u39 : ¬ P 243 := fun opp => c1619 opp u6 u4
  have u40 : ¬ P 251 := fun opp => c1583 opp u6 u4
  have u41 : ¬ P 255 := fun opp => c1565 opp u9 u8
  have u42 : ¬ P 259 := fun opp => c1542 opp u9 u8
  have u43 : ¬ P 247 := fun opp => c1599 opp u6 u5
  have u44 : ¬ P 235 := fun opp => c1668 opp u5 u4
  have u45 : ¬ P 239 := fun opp => c1642 opp u5 u4
  have u46 : ¬ P 241 := fun opp => c761 arg0 opp
  have u47 : ¬ P 261 := fun opp => c1231 arg0 opp u2
  have u48 : ¬ P 249 := fun opp => c1233 arg0 opp u5
  have u49 : ¬ P 245 := fun opp => c1234 arg0 opp u15
  have u50 : ¬ P 237 := fun opp => c1236 arg0 opp u1
  have u51 : ¬ P 265 := fun opp => c2538 arg0 opp u0 u4
  have u52 : ¬ P 257 := fun opp => c2539 arg0 opp u2 u1
  have u53 : P 253 := Classical.byContradiction fun opp => c371 u44 u34 u50 u30 u45 u33 u46 u28 u39 u32 u49 u27 u43 u31 u48 u26 u40 u35 opp u29
  have u54 : ¬ P 273 := fun opp => c776 opp u53
  have u55 : ¬ P 269 := fun opp => c1511 opp u53 u3
  exact c402 u41 u24 u52 u23 u42 u22 u47 u21 u36 u20 u51 u19 u38 u18 u55 u17 u37 u25 u54 u16

private theorem r3135 (P : Nat → Prop)
    (c20 : C20 P)
    (c22 : C22 P)
    (c27 : C27 P)
    (c35 : C35 P)
    (c3128 : C3128 P)
    (c3070 : C3070 P)
    (c1866 : C1866 P)
    (c1862 : C1862 P)
    (c1897 : C1897 P)
    (c1883 : C1883 P)
    (c1852 : C1852 P)
    (c1848 : C1848 P)
    (c1843 : C1843 P)
    (c1858 : C1858 P)
    (c1836 : C1836 P)
    (c19 : C19 P)
    (c3105 : C3105 P)
    (c3 : C3 P)
    (c1817 : C1817 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c51 : C51 P)
    (c1891 : C1891 P)
    (c1909 : C1909 P)
    (c1878 : C1878 P)
    (c1829 : C1829 P)
    (c1871 : C1871 P)
    (c1889 : C1889 P)
    (c1907 : C1907 P)
    (c278 : C278 P)
    : C3135 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 11 := Classical.byContradiction fun opp => c20 arg4 opp
  have u1 : P 13 := Classical.byContradiction fun opp => c22 u0 opp
  have u2 : P 16 := Classical.byContradiction fun opp => c27 u1 opp
  have u3 : P 17 := Classical.byContradiction fun opp => c35 u2 opp
  have u4 : ¬ P 193 := fun opp => c3128 opp arg4
  have u5 : ¬ P 4 := fun opp => c3070 arg1 arg3 u4 opp
  have u6 : ¬ P 185 := fun opp => c1866 opp u3 u5
  have u7 : ¬ P 186 := fun opp => c1862 opp u3 u5
  have u8 : ¬ P 178 := fun opp => c1897 opp arg2 u5
  have u9 : ¬ P 182 := fun opp => c1883 opp arg2 u5
  have u10 : ¬ P 188 := fun opp => c1852 opp arg2 u5
  have u11 : ¬ P 189 := fun opp => c1848 opp arg2 u5
  have u12 : ¬ P 190 := fun opp => c1843 opp arg2 u5
  have u13 : ¬ P 187 := fun opp => c1858 opp u3 arg2
  have u14 : ¬ P 191 := fun opp => c1836 opp u3 arg2
  have u15 : P 20 := Classical.byContradiction fun opp => c19 arg4 opp
  have u16 : ¬ P 2 := fun opp => c3105 opp arg4
  have u17 : ¬ P 1 := fun opp => c3 opp u16
  have u18 : ¬ P 194 := fun opp => c1817 opp u15 u17
  have u19 : P 21 := Classical.byContradiction fun opp => c41 u15 opp
  have u20 : P 23 := Classical.byContradiction fun opp => c42 u19 opp
  have u21 : P 26 := Classical.byContradiction fun opp => c45 u20 opp
  have u22 : P 27 := Classical.byContradiction fun opp => c51 u21 opp
  have u23 : ¬ P 179 := fun opp => c1891 opp arg2 arg0
  have u24 : ¬ P 175 := fun opp => c1909 opp arg2 arg0
  have u25 : ¬ P 183 := fun opp => c1878 opp u3 arg0
  have u26 : ¬ P 192 := fun opp => c1829 opp u22 arg0
  have u27 : ¬ P 184 := fun opp => c1871 opp arg0 u5
  have u28 : ¬ P 180 := fun opp => c1889 opp arg0 u5
  have u29 : ¬ P 176 := fun opp => c1907 opp arg0 u5
  exact c278 u24 u29 arg1 u8 u23 u28 arg3 u9 u25 u27 u6 u7 u13 u10 u11 u12 u14 u26 u4 u18

private theorem r3136 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3005 : C3005 P)
    (c3002 : C3002 P)
    (c1434 : C1434 P)
    (c23 : C23 P)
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
    (c22 : C22 P)
    (c27 : C27 P)
    (c463 : C463 P)
    (c440 : C440 P)
    (c434 : C434 P)
    (c1420 : C1420 P)
    (c1418 : C1418 P)
    (c2587 : C2587 P)
    (c433 : C433 P)
    : C3136 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 287 := fun opp => c3002 opp
  have u5 : ¬ P 293 := fun opp => c1434 opp arg1 u3
  have u6 : P 12 := Classical.byContradiction fun opp => c23 arg3 opp
  have u7 : ¬ P 290 := fun opp => c457 opp arg3 u6 u0 u1 u2
  have u8 : ¬ P 288 := fun opp => c454 opp arg3 u6 u0 u1 u2
  have u9 : ¬ P 286 := fun opp => c451 opp arg3 u6 u0 u1 u2
  have u10 : ¬ P 284 := fun opp => c448 opp arg3 u6 u0 u1 u2
  have u11 : ¬ P 282 := fun opp => c445 opp arg3 u6 u0 u1 u2
  have u12 : ¬ P 280 := fun opp => c442 opp arg3 u6 u0 u1 u2
  have u13 : ¬ P 278 := fun opp => c439 opp arg3 u6 u0 u1 u2
  have u14 : ¬ P 276 := fun opp => c436 opp arg3 u6 u0 u1 u2
  have u15 : ¬ P 283 := fun opp => c1458 opp u1 u6
  have u16 : ¬ P 291 := fun opp => c1440 opp u1 u6
  have u17 : ¬ P 292 := fun opp => c1438 opp u2 u6
  have u18 : P 13 := Classical.byContradiction fun opp => c22 arg3 opp
  have u19 : P 16 := Classical.byContradiction fun opp => c27 u18 opp
  have u20 : ¬ P 294 := fun opp => c463 opp arg3 u6 u0 u1 u2
  have u21 : ¬ P 279 := fun opp => c440 opp arg3 u6 u0 u1 u2
  have u22 : ¬ P 275 := fun opp => c434 opp arg3 u6 u0 u1 u2
  have u23 : ¬ P 277 := fun opp => c1420 arg0 opp u19
  have u24 : ¬ P 281 := fun opp => c1418 arg0 opp arg1
  have u25 : ¬ P 285 := fun opp => c2587 arg0 opp arg1 u6
  exact c433 u22 u14 u23 u13 u21 u12 u24 u11 u15 u10 u25 u9 u4 u8 arg2 u7 u16 u17 u5 u20

private theorem r3137 (P : Nat → Prop)
    (c2999 : C2999 P)
    (c3001 : C3001 P)
    (c3008 : C3008 P)
    (c3005 : C3005 P)
    (c3002 : C3002 P)
    (c3113 : C3113 P)
    (c1434 : C1434 P)
    (c19 : C19 P)
    (c41 : C41 P)
    (c42 : C42 P)
    (c45 : C45 P)
    (c50 : C50 P)
    (c1254 : C1254 P)
    (c20 : C20 P)
    (c23 : C23 P)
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
    (c22 : C22 P)
    (c28 : C28 P)
    (c463 : C463 P)
    (c440 : C440 P)
    (c434 : C434 P)
    (c1396 : C1396 P)
    (c1397 : C1397 P)
    (c2580 : C2580 P)
    (c433 : C433 P)
    : C3137 P := by
  intro arg0 arg1 arg2
  have u0 : P 15 := Classical.byContradiction fun opp => c2999 opp
  have u1 : P 18 := Classical.byContradiction fun opp => c3001 opp
  have u2 : P 32 := Classical.byContradiction fun opp => c3008 opp
  have u3 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u4 : ¬ P 287 := fun opp => c3002 opp
  have u5 : P 273 := Classical.byContradiction fun opp => c3113 arg1 opp arg2
  have u6 : ¬ P 293 := fun opp => c1434 opp u5 u3
  have u7 : P 20 := Classical.byContradiction fun opp => c19 arg2 opp
  have u8 : P 21 := Classical.byContradiction fun opp => c41 u7 opp
  have u9 : P 23 := Classical.byContradiction fun opp => c42 u8 opp
  have u10 : P 26 := Classical.byContradiction fun opp => c45 u9 opp
  have u11 : P 30 := Classical.byContradiction fun opp => c50 u10 opp
  have u12 : ¬ P 289 := fun opp => c1254 arg1 opp u11
  have u13 : P 11 := Classical.byContradiction fun opp => c20 arg2 opp
  have u14 : P 12 := Classical.byContradiction fun opp => c23 u13 opp
  have u15 : ¬ P 290 := fun opp => c457 opp u13 u14 u0 u1 u2
  have u16 : ¬ P 288 := fun opp => c454 opp u13 u14 u0 u1 u2
  have u17 : ¬ P 286 := fun opp => c451 opp u13 u14 u0 u1 u2
  have u18 : ¬ P 284 := fun opp => c448 opp u13 u14 u0 u1 u2
  have u19 : ¬ P 282 := fun opp => c445 opp u13 u14 u0 u1 u2
  have u20 : ¬ P 280 := fun opp => c442 opp u13 u14 u0 u1 u2
  have u21 : ¬ P 278 := fun opp => c439 opp u13 u14 u0 u1 u2
  have u22 : ¬ P 276 := fun opp => c436 opp u13 u14 u0 u1 u2
  have u23 : ¬ P 283 := fun opp => c1458 opp u1 u14
  have u24 : ¬ P 291 := fun opp => c1440 opp u1 u14
  have u25 : ¬ P 292 := fun opp => c1438 opp u2 u14
  have u26 : P 13 := Classical.byContradiction fun opp => c22 u13 opp
  have u27 : P 14 := Classical.byContradiction fun opp => c28 u26 opp
  have u28 : ¬ P 294 := fun opp => c463 opp u13 u14 u0 u1 u2
  have u29 : ¬ P 279 := fun opp => c440 opp u13 u14 u0 u1 u2
  have u30 : ¬ P 275 := fun opp => c434 opp u13 u14 u0 u1 u2
  have u31 : ¬ P 285 := fun opp => c1396 arg0 opp u27
  have u32 : ¬ P 281 := fun opp => c1397 arg0 opp u11
  have u33 : ¬ P 277 := fun opp => c2580 arg0 opp u11 u13
  exact c433 u30 u22 u33 u21 u29 u20 u32 u19 u23 u18 u31 u17 u4 u16 u12 u15 u24 u25 u6 u28

private theorem r3138 (P : Nat → Prop)
    (c3009 : C3009 P)
    (c3005 : C3005 P)
    (c17 : C17 P)
    (c1695 : C1695 P)
    (c1732 : C1732 P)
    (c1720 : C1720 P)
    (c1709 : C1709 P)
    (c1683 : C1683 P)
    (c1679 : C1679 P)
    (c343 : C343 P)
    (c349 : C349 P)
    (c355 : C355 P)
    (c361 : C361 P)
    (c346 : C346 P)
    (c352 : C352 P)
    (c358 : C358 P)
    (c364 : C364 P)
    (c340 : C340 P)
    : C3138 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7
  have u0 : P 29 := Classical.byContradiction fun opp => c3009 opp
  have u1 : P 19 := Classical.byContradiction fun opp => c3005 opp
  have u2 : P 9 := Classical.byContradiction fun opp => c17 arg5 opp
  have u3 : ¬ P 227 := fun opp => c1695 opp u1 u2
  have u4 : ¬ P 215 := fun opp => c1732 opp u2 arg5
  have u5 : ¬ P 219 := fun opp => c1720 opp u2 arg5
  have u6 : ¬ P 223 := fun opp => c1709 opp u1 arg5
  have u7 : ¬ P 231 := fun opp => c1683 opp u1 arg5
  have u8 : ¬ P 232 := fun opp => c1679 opp u0 arg5
  have u9 : ¬ P 216 := fun opp => c343 opp arg0 arg5 u2 u1 u0
  have u10 : ¬ P 220 := fun opp => c349 opp arg0 arg5 u2 u1 u0
  have u11 : ¬ P 224 := fun opp => c355 opp arg0 arg5 u2 u1 u0
  have u12 : ¬ P 228 := fun opp => c361 opp arg0 arg5 u2 u1 u0
  have u13 : ¬ P 218 := fun opp => c346 opp arg0 arg5 u2 u1 u0
  have u14 : ¬ P 222 := fun opp => c352 opp arg0 arg5 u2 u1 u0
  have u15 : ¬ P 226 := fun opp => c358 opp arg0 arg5 u2 u1 u0
  have u16 : ¬ P 230 := fun opp => c364 opp arg0 arg5 u2 u1 u0
  exact c340 u4 u9 arg2 u13 u5 u10 arg3 u14 u6 u11 arg1 u15 u3 u12 arg6 u16 u7 u8 arg4 arg7

theorem deriveD5 (P : Nat → Prop)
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
    (hB56 : B56 P)
    (hB57 : B57 P)
    (hB58 : B58 P)
    (hB59 : B59 P)
    (hB6 : B6 P)
    (hB60 : B60 P)
    (hB61 : B61 P)
    (hB62 : B62 P)
    (hB63 : B63 P)
    (hB64 : B64 P)
    (hB7 : B7 P)
    (hB8 : B8 P)
    (hB9 : B9 P)
    (hD1 : D1 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD4 : D4 P)
    : D5 P := by
  have c3093 := r3093 P hB0.c2 hB0.c19 hB2.c91 hB1.c85 hB1.c82 hB1.c79 hB1.c76 hB1.c73 hB1.c70 hB1.c67 hB1.c64 hB0.c41 hB0.c42 hB0.c45 hB0.c20 hB0.c22 hB0.c27 hB0.c4 hB0.c10 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB52.c2366 hB52.c2354 hB52.c2376 hB52.c2356 hB53.c2392 hB52.c2384 hB43.c1945 hB44.c1986 hB43.c1970 hB42.c1924 hB43.c1959 hB42.c1927 hB18.c812 hB43.c1965 hB51.c2315 hB59.c2659 hB62.c2811 hB35.c1593 hB43.c1953 hB42.c1920 hB5.c247 hD4.c3068 hB61.c2746 hB63.c2875 hB35.c1579 hB1.c61
  have c3098 := r3098 P hB0.c20 hB0.c23 hB0.c4 hB0.c11 hB49.c2237 hB0.c5 hB50.c2252 hB49.c2216 hB0.c19 hB0.c41 hB0.c43 hB49.c2213 hB50.c2280 hB50.c2264 hB51.c2309 hB52.c2348 hB51.c2332 hB51.c2322 hB50.c2293 hB50.c2291 hB51.c2338 hB51.c2313 hB49.c2223 hB49.c2229 hB49.c2242 hB49.c2246 hB51.c2320 hB51.c2330 hB52.c2345 hB52.c2346 hB51.c2307 hB49.c2234 hB51.c2299 hB51.c2304 hB51.c2317 hB51.c2329 hB50.c2257 hB50.c2261 hB50.c2262 hB50.c2270 hB50.c2277 hB50.c2278 hB49.c2250 hD4.c3079 hD4.c3088 hB2.c123 hB48.c2204
  have c3099 := r3099 P hD3.c3037 hD3.c3005 hD2.c2999 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB0.c20 hB0.c22 hB0.c27 hB0.c4 hB0.c10 c3098 hB0.c1 hB0.c2 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 c3093 hB0.c43 hB0.c5 hB0.c11 hB0.c23 hB3.c153 hB3.c147 hB3.c144 hB3.c141 hB3.c138 hB2.c135 hB2.c132 hB2.c129 hB2.c126 hB2.c122 hB2.c116 hB2.c113 hB2.c110 hB2.c107 hB2.c101 hB2.c98 hB2.c95 hB49.c2237 hB43.c1945 hB44.c1986 hB43.c1970 hB50.c2252 hB49.c2216 hB49.c2213 hB50.c2280 hB50.c2264 hB42.c1924 hB43.c1959 hB42.c1927 hB51.c2309 hB52.c2348 hB51.c2332 hB51.c2322 hB50.c2293 hB50.c2291 hB0.c35 hD4.c3079 hB2.c92 hB49.c2225 hB2.c123 hB42.c1919 hB43.c1936 hB60.c2735 hB60.c2740 hB64.c2883 hB5.c247
  have c3100 := r3100 P hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB0.c20 hB0.c22 hB0.c27 hB0.c4 hB0.c10 c3098 hB0.c1 hB0.c2 hB6.c277 hB6.c271 hB5.c268 hB5.c265 hB5.c262 hB5.c259 hB5.c256 hB5.c253 hB5.c250 hB3.c172 hB3.c166 hB4.c184 hB4.c181 hB3.c179 hB3.c178 hB3.c175 hB3.c173 hB3.c169 hB3.c167 hB3.c163 hB3.c161 hB3.c160 hB3.c157 hB3.c155 hB43.c1945 hB44.c1986 hB43.c1970 hB42.c1924 hB43.c1959 hB42.c1927 hB60.c2726 hB60.c2741 hB43.c1937 hB43.c1952 hD4.c3084 hB5.c247 hB43.c1978
  have c3101 := r3101 P hB35.c1578 hB35.c1579 hB1.c61
  have c3102 := r3102 P hD1.c2943 hD2.c3000 hD2.c3001 hD3.c3005 hD2.c2999 hD3.c3011 hD3.c3012 c3100 c3098 hB0.c19 hB0.c1 hB0.c2 hB2.c91 hB1.c85 hB1.c82 hB1.c79 hB1.c76 hB1.c73 hB1.c70 hB1.c67 hB1.c64 hB52.c2366 hD4.c3064 hB52.c2354 hB52.c2376 hB52.c2356 hB53.c2392 hB52.c2384 hB0.c41 hB0.c42 hB0.c20 hB0.c22 hB0.c4 hB0.c10 hB3.c172 hB3.c166 hB4.c184 hB4.c181 hB3.c179 hB3.c178 hB3.c175 hB3.c173 hB3.c169 hB3.c167 hB3.c163 hB3.c161 hB3.c160 hB3.c157 hB3.c155 hB0.c15 hB0.c28 hB0.c5 hB1.c46 hB4.c209 hB4.c203 hB4.c206 hB4.c215 hB4.c200 hB4.c197 hB4.c194 hB4.c191 hB4.c188 hB0.c43 hB0.c11 hB0.c23 hB3.c153 hB3.c147 hB3.c144 hB3.c141 hB3.c138 hB2.c135 hB2.c132 hB2.c129 hB2.c126 hB0.c17 hB5.c240 hB5.c237 hB5.c234 hB5.c228 hB4.c222 hB5.c246 hB5.c243 hB5.c231 hB5.c229 hB4.c225 hB4.c223 hB4.c219 hB4.c217 hB45.c2029 hB44.c2007 hB47.c2142 hB47.c2126 hB46.c2099 hB49.c2237 hB50.c2252 hB49.c2216 hB46.c2074 hB47.c2116 hB46.c2080 hB49.c2213 hB50.c2280 hB50.c2264 hB0.c27 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB30.c1390 hB30.c1352 hB35.c1619 hB35.c1583 hB0.c35 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB35.c1599 hB10.c471 hB10.c465 hB37.c1668 hB36.c1642 c3099 hB17.c784 hB36.c1636 hB51.c2327 hB61.c2786 hB62.c2792 hB35.c1612 hB48.c2188 hD4.c3091 hB2.c123 hB18.c830 hB44.c1995 hB44.c2016 hB45.c2069 hB46.c2087 hB47.c2149 hB48.c2164 hB49.c2210 hB3.c154 hB47.c2135 c3101 hB8.c371 hB59.c2692 hB4.c185 hB17.c772 hB30.c1380 hB31.c1405 hB45.c2045 hB59.c2691 hB10.c464 hB4.c216 hB57.c2594
  have c3103 := r3103 P hD3.c3009 hD3.c3037 c3100 c3098 hB0.c19 hB0.c1 hB0.c2 hB2.c91 hB1.c85 hB1.c82 hB1.c79 hB1.c76 hB1.c73 hB1.c70 hB1.c67 hB1.c64 hB52.c2366 hB52.c2354 hB52.c2376 hB52.c2356 hB53.c2392 hB52.c2384 hB0.c41 hB0.c42 hB0.c20 hB0.c22 hB0.c4 hB0.c10 hB3.c172 hB3.c166 hB4.c184 hB4.c181 hB3.c179 hB3.c178 hB3.c175 hB3.c173 hB3.c169 hB3.c167 hB3.c163 hB3.c161 hB3.c160 hB3.c157 hB3.c155 c3093 hB2.c122 hB2.c116 hB2.c113 hB2.c110 hB2.c107 hB2.c101 hB2.c98 hB2.c95 hB0.c15 hB0.c17 hB51.c2309 hB52.c2348 hB51.c2332 hB51.c2322 hB50.c2293 hB50.c2291 hB0.c27 hB0.c45 hB1.c50 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB35.c1619 hB35.c1583 hB35.c1599 hB37.c1668 hB36.c1642 c3102 hB58.c2649 hB61.c2781 hB62.c2799 hB62.c2800 hB63.c2877 hB2.c92 hB18.c837 hB47.c2150 hB48.c2165 hB50.c2288 hB3.c154 c3101 hB35.c1610 hB36.c1631 hB36.c1661 hB8.c371
  have c3104 := r3104 P hB0.c4 hB0.c10 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB12.c544 hB11.c538 hB12.c556 hB12.c547 hB12.c541 hB11.c535 hB11.c532 hB11.c529 hB12.c550 hB0.c20 hB0.c22 hB0.c27 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB25.c1156 hB26.c1197 hB25.c1158 hB35.c1619 hB35.c1583 hB26.c1178 hB27.c1222 hB26.c1211 hB35.c1599 hB37.c1668 hB36.c1642 hB16.c757 hB26.c1192 hB35.c1594 hB26.c1206 hB25.c1151 hB58.c2643 hB59.c2670 hB59.c2660 hB11.c526 hB8.c371 hB16.c760
  have c3105 := r3105 P hD3.c3005 hD3.c3037 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB0.c23 hB0.c28 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB34.c1531 hB33.c1505 hB33.c1519 hB35.c1619 hB35.c1583 hB34.c1565 hB34.c1542 hB35.c1599 hB37.c1668 hB36.c1642 hB0.c4 hB50.c2291 hB50.c2293 hB51.c2322 hB51.c2332 hB52.c2348 hB0.c10 hB51.c2309 hB0.c15 hB0.c17 c3098 hB0.c1 hB2.c95 hB2.c98 hB2.c101 hB2.c107 hB2.c110 hB2.c113 hB2.c116 hB2.c122 c3093 hB0.c2 hB3.c155 hB3.c157 hB3.c160 hB3.c161 hB3.c163 hB3.c167 hB3.c169 hB3.c173 hB3.c175 hB3.c178 hB3.c179 hB4.c181 hB4.c184 hB3.c166 hB3.c172 hB52.c2384 hB53.c2392 hB52.c2356 hB52.c2376 hB52.c2354 hB52.c2366 hB1.c64 hB1.c67 hB1.c70 hB1.c73 hB1.c76 hB1.c79 hB1.c82 hB1.c85 hB2.c91 c3100 c3104 c3103 hB17.c780 hB33.c1526 hB34.c1537 hB34.c1574 hB35.c1592 hB50.c2258 hB50.c2259 hB59.c2658 hB59.c2669 hB61.c2775 hB8.c371 hB2.c92 hD1.c2948 hB36.c1661 hB18.c837 hB47.c2150 hB48.c2165 hB50.c2288 hB8.c402 hB3.c154 hB33.c1501 hB61.c2780 hB1.c61
  have c3106 := r3106 P c3105 hB0.c3 hB0.c1 hB0.c19 hB0.c41 hB0.c43 hB50.c2260 hB50.c2261
  have c3107 := r3107 P c3105 hB0.c3 hB46.c2094 hB0.c20 hB0.c22 hB0.c28 hB46.c2099 c3106 hB0.c23 hB0.c1 hB49.c2246 hB49.c2242 hB49.c2229 hB49.c2223 hB46.c2108 hB46.c2105 hB46.c2089 hB46.c2085 hB45.c2066 hB49.c2206 hB0.c27 hB0.c35 hB0.c19 hB0.c41 hB0.c42 hB1.c46 hB0.c43 hB0.c6 hB50.c2264 hB50.c2280 hB49.c2213 hB46.c2080 hB47.c2116 hB46.c2074 hB49.c2216 hB50.c2252 hB47.c2121 hB47.c2123 hB47.c2124 hB47.c2132 hB47.c2139 hB47.c2140 hB46.c2112 hB50.c2257 hB50.c2262 hB50.c2270 hB50.c2277 hB50.c2278 hB49.c2250 hB47.c2126 hB47.c2142 hB49.c2237 hB49.c2234 hB2.c123 hB4.c185 hB45.c2069
  have c3110 := r3110 P hD1.c2943 hD3.c3009 hD2.c3000 hD3.c3014 hB19.c877 hB0.c41 hB0.c42 hB1.c46 hB22.c997 hB21.c976 hB21.c975 hB13.c626 hB13.c620 hB14.c643 hB14.c640 hB14.c637 hB14.c634 hB14.c631 hB13.c628 hB13.c625 hB13.c622 hB14.c649 hB0.c45 hB0.c43 hB22.c999 hB22.c1006 hD4.c3074 hD4.c3073 hD4.c3076 hB13.c619
  have c3113 := r3113 P hB0.c20 hB0.c23 hB27.c1256 hD4.c3062
  have c3116 := r3116 P hD3.c3005 hD2.c3003 hD2.c3001 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 hB39.c1770 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB40.c1810 hB39.c1794 hB39.c1783 hB38.c1752 hB38.c1747 hB39.c1758 hB38.c1741 hB38.c1735 hB28.c1301 hB28.c1302 hB56.c2553 hD4.c3054 hB39.c1757 hB39.c1773 hB39.c1765 hB39.c1786 hB39.c1799 hB39.c1779 hB39.c1792 hB40.c1808 hB6.c309
  have c3117 := r3117 P hD2.c3003 hD2.c3001 hB39.c1770 hB40.c1810 hB39.c1794 hB39.c1783 hB38.c1752 hB38.c1747 hB39.c1757 hB39.c1773 hB39.c1776 hB39.c1765 hB39.c1786 hB39.c1789 hB39.c1799 hB40.c1805 hB39.c1779 hB39.c1792 hB40.c1808 hB6.c309
  have c3119 := r3119 P hD3.c3005 hB0.c20 hB0.c22 hB0.c27 hB38.c1735 hB38.c1741 hB39.c1758 hB0.c35 hB40.c1827 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 c3117 hB0.c10 hB43.c1945 hB44.c1986 hB43.c1970 hB42.c1924 hB43.c1959 hB42.c1927 hB40.c1823 hB17.c802 c3105 hB0.c3 hB42.c1916 hB43.c1976 hB44.c1983 hB42.c1934 hB43.c1950 hB43.c1955 hB43.c1957 hB43.c1964 hB43.c1967 hB43.c1968 hB44.c1984 hB43.c1942 hB5.c247
  have c3120 := r3120 P hD2.c3000 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 c3107 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB0.c43 hB33.c1494 hB0.c23 hB0.c28 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB34.c1531 hB33.c1505 hB33.c1519 hB34.c1565 hB34.c1542 hB19.c895 hB53.c2415 hB53.c2416 hB19.c893 hB8.c402
  have c3121 := r3121 P hD2.c3001 hD1.c2944 hD3.c3005 hD3.c3006 hD3.c3007 hB38.c1735 hB38.c1741 hB39.c1758 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 c3117 c3116 hB0.c43 hB33.c1494 c3113 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB20.c933 hB20.c936 hB10.c495 hD4.c3054 hB28.c1278
  have c3122 := r3122 P hD2.c3001 hD3.c3005 hD1.c2944 hD3.c3006 hD3.c3007 c3116 hB0.c19 hB0.c41 hB0.c43 hB33.c1494 c3113 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB27.c1244 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB0.c42 hB0.c45 hB28.c1278 hB29.c1324 hB10.c495
  have c3123 := r3123 P hD3.c3009 hD1.c2944 hD3.c3005 hD2.c3001 hD2.c3003 hD3.c3006 hD3.c3007 hD3.c3010 hB16.c762 c3122 c3105 hB19.c879 c3120 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 hB38.c1735 hB38.c1741 hB39.c1758 c3117 hB7.c333 hB7.c327 hB7.c321 hB6.c315 hB7.c330 hB7.c324 hB7.c318 hB6.c312 c3116 hB39.c1770 hB40.c1810 hB39.c1794 hB39.c1783 hB38.c1752 hB38.c1747 c3107 hB0.c43 hB33.c1494 c3113 hB19.c882 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 c3121 hB6.c309 hB17.c766 hB20.c917 hB10.c495 hB14.c650 hB16.c732
  have c3124 := r3124 P hD2.c3001 hD3.c3005 hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3010 hD3.c3006 hD3.c3007 c3120 c3116 hB0.c19 hB0.c41 hB0.c43 hB33.c1494 c3113 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 c3105 hB19.c882 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB16.c762 hB19.c879 c3123 hB16.c728 hB20.c937 hB28.c1279 hB14.c650 hB10.c495 hB16.c732
  have c3125 := r3125 P hD2.c3001 hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3005 hD3.c3010 hD3.c3006 hD3.c3007 c3105 hB38.c1735 hB38.c1741 hB39.c1758 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 c3117 hB62.c2831 hB27.c1240 c3120 c3116 hB0.c43 hB33.c1494 c3113 hB19.c882 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB16.c728 hB20.c937 hB28.c1279 hB14.c650 hB10.c495 hB16.c732
  have c3126 := r3126 P hD3.c3009 hD1.c2944 hD3.c3005 hD2.c3001 hD2.c3003 hD3.c3006 hD3.c3007 hD3.c3010 c3120 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB40.c1827 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 hB38.c1735 hB38.c1741 hB39.c1758 c3117 hB7.c333 hB7.c327 hB7.c321 hB6.c315 hB7.c330 hB7.c324 hB7.c318 hB6.c312 c3116 hB39.c1770 hB40.c1810 hB39.c1794 hB39.c1783 hB38.c1752 hB38.c1747 c3107 hB0.c43 hB33.c1494 c3113 c3105 hB19.c882 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB27.c1240 hB62.c2831 c3122 c3125 c3121 hB6.c309 hB17.c766 hB20.c917 hB10.c495 hB14.c650 hB16.c732
  have c3127 := r3127 P hD3.c3009 hD1.c2944 hD2.c3001 hD2.c3003 hD3.c3005 hD3.c3006 hD3.c3007 hD3.c3010 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB40.c1826 hB0.c17 hB40.c1823 c3124 hB0.c20 hB0.c22 hB0.c27 hB38.c1735 hB38.c1741 hB39.c1758 hB0.c35 hB40.c1827 c3117 hB42.c1927 hB0.c10 c3119 hB5.c262 hB5.c253 hB6.c271 hB5.c268 hB43.c1945 hB43.c1959 hB17.c802 hB5.c265 hB5.c259 hB5.c250 hB44.c1986 hB5.c256 hB43.c1970 c3105 hB0.c3 hB42.c1916 hB42.c1924 c3126 hB5.c247 hB27.c1241 c3122 hB16.c724 c3120 hB7.c333 hB7.c327 hB7.c321 hB6.c315 hB7.c330 hB7.c324 hB7.c318 hB6.c312 c3116 hB39.c1770 hB40.c1810 hB39.c1794 hB39.c1783 hB38.c1752 hB38.c1747 c3107 hB0.c43 hB33.c1494 c3113 hB19.c882 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 c3121 hB6.c309 hB17.c766 hB20.c917 hB10.c495 hB14.c650 hB16.c732
  have c3128 := r3128 P hD2.c3001 hD2.c3003 hD3.c3009 hD1.c2944 hD3.c3005 hD3.c3010 hD3.c3006 hD3.c3007 hB0.c19 c3105 hB0.c3 hB42.c1916 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB19.c882 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB27.c1244 hB14.c653 hB14.c656 hB14.c659 hB14.c662 hB14.c663 hB14.c665 hB14.c668 hB14.c671 hB14.c674 hB14.c675 hB15.c680 hB14.c651 hB14.c657 hB11.c519 hB11.c516 hB11.c513 hB11.c510 hB11.c508 hB11.c507 hB11.c504 hB11.c501 hB11.c498 hB11.c502 hB11.c496 hB11.c525 hB0.c43 hB17.c802 hB33.c1494 hB38.c1735 hB38.c1741 hB39.c1758 hB40.c1823 hB40.c1826 hB40.c1827 c3113 hB0.c17 c3116 c3117 hB0.c10 hB42.c1927 hB43.c1959 hB42.c1924 hB43.c1970 hB44.c1986 hB43.c1945 c3119 hB5.c253 hB5.c250 hB5.c256 hB5.c259 hB5.c262 hB5.c265 hB5.c268 hB6.c271 c3120 c3124 c3126 hB5.c247 hB16.c724 hB27.c1241 c3127 hB16.c728 hB20.c937 hB28.c1279 hB14.c650 hB10.c495 hB16.c732
  have c3130 := r3130 P hD2.c2999 hD1.c2943 hD3.c3005 hD3.c3011 hD3.c3012 hB0.c20 hB0.c23 hB29.c1321 hB29.c1319 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB0.c22 hB0.c28 hB30.c1390 hB30.c1352 hB10.c494 hB10.c482 hB10.c488 hB10.c476 hB10.c473 hB10.c467 hB10.c485 hB10.c479 hB10.c470 hB10.c471 hB10.c465 hB54.c2453 hB54.c2454 hB10.c464
  have c3132 := r3132 P hD2.c2999 hB0.c17 hB0.c19 hB0.c41 hB24.c1116 hB25.c1132 c3113 hD4.c3045 hB23.c1077
  have c3133 := r3133 P hD2.c3001 hD2.c2999 hD1.c2944 hD3.c3005 hB0.c20 hB0.c22 hB0.c27 hB0.c35 hB0.c23 hB0.c28 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB1.c57 hB9.c432 hB9.c426 hB9.c423 hB9.c420 hB9.c417 hB9.c414 hB9.c411 hB9.c408 hB8.c405 hB33.c1503 hB8.c395 hB8.c389 hB8.c383 hB8.c401 hB8.c377 hB8.c392 hB8.c386 hB8.c380 hB8.c374 hB35.c1581 hB34.c1531 hB33.c1505 hB33.c1519 hB35.c1619 hB35.c1583 hB34.c1565 hB34.c1542 hB35.c1599 hB37.c1668 hB36.c1642 hB16.c761 hB27.c1231 hB27.c1233 hB27.c1234 hB27.c1236 hB56.c2538 hB56.c2539 hB8.c371 hB17.c776 hB33.c1511 hB8.c402
  have c3135 := r3135 P hB0.c20 hB0.c22 hB0.c27 hB0.c35 c3128 hD4.c3070 hB41.c1866 hB41.c1862 hB42.c1897 hB41.c1883 hB41.c1852 hB41.c1848 hB40.c1843 hB41.c1858 hB40.c1836 hB0.c19 c3105 hB0.c3 hB40.c1817 hB0.c41 hB0.c42 hB0.c45 hB1.c51 hB42.c1891 hB42.c1909 hB41.c1878 hB40.c1829 hB41.c1871 hB41.c1889 hB42.c1907 hB6.c278
  have c3136 := r3136 P hD2.c2999 hD2.c3001 hD3.c3008 hD3.c3005 hD2.c3002 hB31.c1434 hB0.c23 hB10.c457 hB10.c454 hB10.c451 hB9.c448 hB9.c445 hB9.c442 hB9.c439 hB9.c436 hB32.c1458 hB31.c1440 hB31.c1438 hB0.c22 hB0.c27 hB10.c463 hB9.c440 hB9.c434 hB31.c1420 hB31.c1418 hB57.c2587 hB9.c433
  have c3137 := r3137 P hD2.c2999 hD2.c3001 hD3.c3008 hD3.c3005 hD2.c3002 c3113 hB31.c1434 hB0.c19 hB0.c41 hB0.c42 hB0.c45 hB1.c50 hB27.c1254 hB0.c20 hB0.c23 hB10.c457 hB10.c454 hB10.c451 hB9.c448 hB9.c445 hB9.c442 hB9.c439 hB9.c436 hB32.c1458 hB31.c1440 hB31.c1438 hB0.c22 hB0.c28 hB10.c463 hB9.c440 hB9.c434 hB31.c1396 hB31.c1397 hB57.c2580 hB9.c433
  have c3138 := r3138 P hD3.c3009 hD3.c3005 hB0.c17 hB37.c1695 hB38.c1732 hB38.c1720 hB37.c1709 hB37.c1683 hB37.c1679 hB7.c343 hB7.c349 hB7.c355 hB8.c361 hB7.c346 hB7.c352 hB7.c358 hB8.c364 hB7.c340
  exact ⟨c3093, c3098, c3099, c3100, c3101, c3102, c3103, c3104, c3105, c3106, c3107, c3110, c3113, c3116, c3117, c3119, c3120, c3121, c3122, c3123, c3124, c3125, c3126, c3127, c3128, c3130, c3132, c3133, c3135, c3136, c3137, c3138⟩
end E827Upper.Ordinary.RUP
