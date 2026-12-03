module

public import Proof.E827UpperOrderGlobalRUPTypes

@[expose] public section

/-! Unit propagation, reconstructed from the LRAT hints. -/
namespace E827Upper.Ordinary.RUP
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option linter.unusedVariables false

private theorem r3856 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c3807 : C3807 P)
    (c3810 : C3810 P)
    (c3806 : C3806 P)
    (c3803 : C3803 P)
    (c3808 : C3808 P)
    (c3800 : C3800 P)
    (c3799 : C3799 P)
    (c3805 : C3805 P)
    (c3809 : C3809 P)
    (c3802 : C3802 P)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c3852 : C3852 P)
    (c26 : C26 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c29 : C29 P)
    (c1097 : C1097 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c23 : C23 P)
    (c2321 : C2321 P)
    (c2294 : C2294 P)
    (c11 : C11 P)
    (c2996 : C2996 P)
    (c2995 : C2995 P)
    (c2994 : C2994 P)
    (c2323 : C2323 P)
    (c2310 : C2310 P)
    (c2308 : C2308 P)
    (c2292 : C2292 P)
    (c2251 : C2251 P)
    (c2217 : C2217 P)
    (c2253 : C2253 P)
    (c2238 : C2238 P)
    (c2235 : C2235 P)
    (c2214 : C2214 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c2281 : C2281 P)
    (c2265 : C2265 P)
    (c2279 : C2279 P)
    (c2263 : C2263 P)
    (c15 : C15 P)
    (c2823 : C2823 P)
    (c1086 : C1086 P)
    (c1112 : C1112 P)
    (c1083 : C1083 P)
    (c3848 : C3848 P)
    (c2222 : C2222 P)
    (c2228 : C2228 P)
    (c2203 : C2203 P)
    (c2211 : C2211 P)
    (c2241 : C2241 P)
    (c2245 : C2245 P)
    (c2256 : C2256 P)
    (c2260 : C2260 P)
    (c3853 : C3853 P)
    (c2312 : C2312 P)
    (c2297 : C2297 P)
    (c2283 : C2283 P)
    (c2289 : C2289 P)
    (c3854 : C3854 P)
    (c2350 : C2350 P)
    (c2352 : C2352 P)
    (c2358 : C2358 P)
    (c2361 : C2361 P)
    (c2368 : C2368 P)
    (c2371 : C2371 P)
    (c2380 : C2380 P)
    (c3855 : C3855 P)
    (c123 : C123 P)
    (c2272 : C2272 P)
    (c2273 : C2273 P)
    (c3187 : C3187 P)
    (c61 : C61 P)
    (c2342 : C2342 P)
    : C3856 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 47 := fun opp => c3807 opp
  have u4 : ¬ P 35 := fun opp => c3810 opp
  have u5 : ¬ P 44 := fun opp => c3806 opp
  have u6 : ¬ P 36 := fun opp => c3803 opp
  have u7 : ¬ P 43 := fun opp => c3808 opp
  have u8 : ¬ P 48 := fun opp => c3800 opp
  have u9 : ¬ P 52 := fun opp => c3799 opp
  have u10 : ¬ P 51 := fun opp => c3805 opp
  have u11 : ¬ P 39 := fun opp => c3809 opp
  have u12 : ¬ P 40 := fun opp => c3802 opp
  have u13 : P 31 := Classical.byContradiction fun opp => c52 arg3 opp
  have u14 : ¬ P 8 := fun opp => c3850 opp u13
  have u15 : P 13 := Classical.byContradiction fun opp => c3852 opp arg1 arg2 u14
  have u16 : P 23 := Classical.byContradiction fun opp => c26 u15 opp
  have u17 : P 17 := Classical.byContradiction fun opp => c30 arg1 opp
  have u18 : P 26 := Classical.byContradiction fun opp => c2960 opp u17
  have u19 : P 24 := Classical.byContradiction fun opp => c29 arg1 opp
  have u20 : ¬ P 367 := fun opp => c1097 opp arg3 u19
  have u21 : ¬ P 6 := fun opp => c13 opp u14
  have u22 : ¬ P 3 := fun opp => c6 opp u21
  have u23 : ¬ P 2 := fun opp => c5 opp u22
  have u24 : ¬ P 11 := fun opp => c23 opp arg2
  have u25 : ¬ P 64 := fun opp => c2321 opp u23 u24
  have u26 : ¬ P 71 := fun opp => c2294 opp u23 u24
  have u27 : ¬ P 5 := fun opp => c11 opp u21
  have u28 : ¬ P 69 := fun opp => c2996 opp u24 u0 u23 u27
  have u29 : ¬ P 65 := fun opp => c2995 opp u24 u0 u23 u27
  have u30 : ¬ P 61 := fun opp => c2994 opp u24 u0 u23 u27
  have u31 : ¬ P 63 := fun opp => c2323 opp u0 u24
  have u32 : ¬ P 67 := fun opp => c2310 opp u0 u24
  have u33 : ¬ P 68 := fun opp => c2308 opp u27 u24
  have u34 : ¬ P 72 := fun opp => c2292 opp u27 u24
  have u35 : ¬ P 84 := fun opp => c2251 opp u22 arg2
  have u36 : ¬ P 91 := fun opp => c2217 opp u22 arg2
  have u37 : ¬ P 83 := fun opp => c2253 opp u0 arg2
  have u38 : ¬ P 87 := fun opp => c2238 opp u0 arg2
  have u39 : ¬ P 88 := fun opp => c2235 opp u21 arg2
  have u40 : ¬ P 92 := fun opp => c2214 opp u21 arg2
  have u41 : ¬ P 55 := fun opp => c2349 opp u0 u27
  have u42 : ¬ P 59 := fun opp => c2333 opp u0 u27
  have u43 : ¬ P 56 := fun opp => c2347 opp u23 u27
  have u44 : ¬ P 60 := fun opp => c2331 opp u23 u27
  have u45 : ¬ P 75 := fun opp => c2281 opp u0 u21
  have u46 : ¬ P 79 := fun opp => c2265 opp u0 u21
  have u47 : ¬ P 76 := fun opp => c2279 opp u22 u21
  have u48 : ¬ P 80 := fun opp => c2263 opp u22 u21
  have u49 : ¬ P 7 := fun opp => c15 opp u14
  have u50 : ¬ P 42 := fun opp => c2823 opp arg0 u22 u14
  have u51 : ¬ P 371 := fun opp => c1086 opp arg3 arg0
  have u52 : ¬ P 363 := fun opp => c1112 opp arg3 arg0
  have u53 : ¬ P 372 := fun opp => c1083 opp u13 arg0
  have u54 : ¬ P 9 := fun opp => c3848 arg2 arg0 opp
  have u55 : ¬ P 90 := fun opp => c2222 opp arg0 u21
  have u56 : ¬ P 89 := fun opp => c2228 opp arg0 u21
  have u57 : ¬ P 94 := fun opp => c2203 opp arg0 u21
  have u58 : ¬ P 93 := fun opp => c2211 opp arg0 u21
  have u59 : ¬ P 86 := fun opp => c2241 opp arg0 u22
  have u60 : ¬ P 85 := fun opp => c2245 opp arg0 u22
  have u61 : ¬ P 82 := fun opp => c2256 opp arg0 u22
  have u62 : ¬ P 81 := fun opp => c2260 opp arg0 u22
  have u63 : P 21 := Classical.byContradiction fun opp => c3853 opp u53 u52 u51 arg0 u18 u20 u19
  have u64 : ¬ P 66 := fun opp => c2312 opp u63 u23
  have u65 : ¬ P 70 := fun opp => c2297 opp u63 u27
  have u66 : ¬ P 74 := fun opp => c2283 opp u63 u27
  have u67 : ¬ P 73 := fun opp => c2289 opp u63 u27
  have u68 : P 20 := Classical.byContradiction fun opp => c3854 opp u67 u66 u65 u64 u62 u61 u60 u59 u58 u57 u56 u55 u54 u16 u19 arg2 u21
  have u69 : ¬ P 54 := fun opp => c2350 opp u68 u1
  have u70 : ¬ P 53 := fun opp => c2352 opp u68 u1
  have u71 : ¬ P 50 := fun opp => c2358 opp u68 u1
  have u72 : ¬ P 49 := fun opp => c2361 opp u68 u1
  have u73 : ¬ P 46 := fun opp => c2368 opp u68 u2
  have u74 : ¬ P 45 := fun opp => c2371 opp u68 u2
  have u75 : ¬ P 41 := fun opp => c2380 opp u68 u2
  have u76 : ¬ P 78 := fun opp => c3855 opp u75 u74 u73 u72 u71 u70 u69 u67 u66 u65 u64 u54 u50 u24 u14
  have u77 : P 77 := Classical.byContradiction fun opp => c123 u45 u47 opp u76 u46 u48 u62 u61 u37 u35 u60 u59 u38 u39 u56 u55 u36 u40 u58 u57
  have u78 : ¬ P 58 := fun opp => c2272 u77 opp u54
  have u79 : ¬ P 38 := fun opp => c2273 u77 opp u14
  have u80 : P 57 := Classical.byContradiction fun opp => c3187 u34 u31 u30 opp u28 u33 u43 u44 u42 u29 u66 u41 u32 u64 u65 u26 u25 u78 u67
  have u81 : P 37 := Classical.byContradiction fun opp => c61 u4 u6 opp u79 u11 u12 u75 u50 u7 u5 u74 u73 u3 u8 u72 u71 u10 u9 u70 u69
  exact c2342 u80 u81 u49

private theorem r3857 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c3804 : C3804 P)
    (c23 : C23 P)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c11 : C11 P)
    (c15 : C15 P)
    (c29 : C29 P)
    (c30 : C30 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c3852 : C3852 P)
    (c26 : C26 P)
    (c27 : C27 P)
    (c3856 : C3856 P)
    (c43 : C43 P)
    (c3837 : C3837 P)
    (c41 : C41 P)
    (c3339 : C3339 P)
    : C3857 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 1 := fun opp => c3801 opp
  have u3 : ¬ P 0 := fun opp => c3804 opp
  have u4 : ¬ P 11 := fun opp => c23 opp arg1
  have u5 : P 31 := Classical.byContradiction fun opp => c52 arg2 opp
  have u6 : ¬ P 8 := fun opp => c3850 opp u5
  have u7 : ¬ P 6 := fun opp => c13 opp u6
  have u8 : ¬ P 3 := fun opp => c6 opp u7
  have u9 : ¬ P 2 := fun opp => c5 opp u8
  have u10 : ¬ P 5 := fun opp => c11 opp u7
  have u11 : ¬ P 7 := fun opp => c15 opp u6
  have u12 : P 24 := Classical.byContradiction fun opp => c29 arg0 opp
  have u13 : P 17 := Classical.byContradiction fun opp => c30 arg0 opp
  have u14 : P 26 := Classical.byContradiction fun opp => c2960 opp u13
  have u15 : P 30 := Classical.byContradiction fun opp => c50 u14 opp
  have u16 : P 13 := Classical.byContradiction fun opp => c3852 opp arg0 arg1 u6
  have u17 : P 23 := Classical.byContradiction fun opp => c26 u16 opp
  have u18 : P 16 := Classical.byContradiction fun opp => c27 u16 opp
  have u19 : ¬ P 22 := fun opp => c3856 opp arg0 arg1 arg2
  have u20 : ¬ P 21 := fun opp => c43 opp u19
  have u21 : P 9 := Classical.byContradiction fun opp => c3837 u12 opp u19 u8
  have u22 : ¬ P 20 := fun opp => c41 opp u20
  exact c3339 arg1 u18 u3 u2 u9 u8 u1 u10 u7 u11 u0 u4 u19 u21 u6 arg0 u13 u22 u20 u16 u17 u12 u14 arg2 u15 u5

private theorem r3858 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c2435 : C2435 P)
    (c43 : C43 P)
    (c41 : C41 P)
    (c1882 : C1882 P)
    (c1846 : C1846 P)
    (c1826 : C1826 P)
    (c1865 : C1865 P)
    (c1816 : C1816 P)
    (c1861 : C1861 P)
    (c1841 : C1841 P)
    (c1886 : C1886 P)
    (c1903 : C1903 P)
    (c3019 : C3019 P)
    (c2960 : C2960 P)
    (c2195 : C2195 P)
    (c960 : C960 P)
    (c2137 : C2137 P)
    (c5 : C5 P)
    (c3025 : C3025 P)
    (c3831 : C3831 P)
    (c2186 : C2186 P)
    (c3375 : C3375 P)
    : C3858 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : P 31 := Classical.byContradiction fun opp => c52 arg4 opp
  have u2 : ¬ P 8 := fun opp => c3850 opp u1
  have u3 : ¬ P 6 := fun opp => c13 opp u2
  have u4 : ¬ P 3 := fun opp => c6 opp u3
  have u5 : ¬ P 413 := fun opp => c2435 opp arg1 u4 arg3
  have u6 : ¬ P 21 := fun opp => c43 opp arg2
  have u7 : ¬ P 20 := fun opp => c41 opp u6
  have u8 : ¬ P 182 := fun opp => c1882 opp arg4 u3
  have u9 : ¬ P 189 := fun opp => c1846 opp arg4 u2
  have u10 : ¬ P 193 := fun opp => c1826 opp arg4 u2
  have u11 : ¬ P 185 := fun opp => c1865 opp arg4 u3
  have u12 : ¬ P 194 := fun opp => c1816 opp arg4 u2
  have u13 : ¬ P 186 := fun opp => c1861 opp arg4 u3
  have u14 : ¬ P 190 := fun opp => c1841 opp arg4 u2
  have u15 : ¬ P 181 := fun opp => c1886 opp arg4 u3
  have u16 : ¬ P 177 := fun opp => c1903 opp u1 arg2
  have u17 : P 17 := Classical.byContradiction fun opp => c3019 opp u16 u15 u8 u11 u13 u9 u14 u10 u12 u1 u0 u2
  have u18 : P 26 := Classical.byContradiction fun opp => c2960 opp u17
  have u19 : ¬ P 97 := fun opp => c2195 opp u18 u7
  have u20 : ¬ P 414 := fun opp => c960 opp u18 u7
  have u21 : ¬ P 117 := fun opp => c2137 opp arg4 u7
  have u22 : ¬ P 2 := fun opp => c5 opp u4
  have u23 : P 102 := Classical.byContradiction fun opp => c3025 arg0 arg3 u19 u20 u21 opp u2 arg1
  have u24 : P 409 := Classical.byContradiction fun opp => c3831 arg0 u19 u20 arg2 arg3 u2 u22 u5 opp arg4
  have u25 : ¬ P 23 := fun opp => c2186 u23 opp u22
  exact c3375 u24 u25

private theorem r3859 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c1572 : C1572 P)
    (c1589 : C1589 P)
    (c1626 : C1626 P)
    (c1605 : C1605 P)
    (c1669 : C1669 P)
    (c1643 : C1643 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c11 : C11 P)
    (c15 : C15 P)
    (c1582 : C1582 P)
    (c1598 : C1598 P)
    (c1584 : C1584 P)
    (c1618 : C1618 P)
    (c1600 : C1600 P)
    (c1620 : C1620 P)
    (c2961 : C2961 P)
    (c1646 : C1646 P)
    (c1657 : C1657 P)
    (c2956 : C2956 P)
    : C3859 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 arg13
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 4 := fun opp => c3798 opp
  have u2 : ¬ P 254 := fun opp => c1572 opp arg10 arg11
  have u3 : ¬ P 250 := fun opp => c1589 opp arg10 arg11
  have u4 : ¬ P 242 := fun opp => c1626 opp arg10 arg12
  have u5 : ¬ P 246 := fun opp => c1605 opp arg10 arg12
  have u6 : ¬ P 235 := fun opp => c1669 opp u0 arg11
  have u7 : ¬ P 239 := fun opp => c1643 opp u0 arg11
  have u8 : ¬ P 6 := fun opp => c13 opp arg13
  have u9 : ¬ P 3 := fun opp => c6 opp u8
  have u10 : ¬ P 2 := fun opp => c5 opp u9
  have u11 : ¬ P 5 := fun opp => c11 opp u8
  have u12 : ¬ P 7 := fun opp => c15 opp arg13
  have u13 : ¬ P 252 := fun opp => c1582 opp arg11 arg0
  have u14 : ¬ P 248 := fun opp => c1598 opp arg11 arg0
  have u15 : ¬ P 251 := fun opp => c1584 opp arg12 arg0
  have u16 : ¬ P 244 := fun opp => c1618 opp arg12 arg0
  have u17 : ¬ P 247 := fun opp => c1600 opp u0 arg0
  have u18 : ¬ P 243 := fun opp => c1620 opp u0 arg0
  have u19 : P 158 := Classical.byContradiction fun opp => c2961 arg0 arg1 arg3 arg6 arg7 arg8 arg9 u12 arg2 arg4 arg5 u11 opp u1
  have u20 : ¬ P 238 := fun opp => c1646 opp u19 u10
  have u21 : ¬ P 237 := fun opp => c1657 opp u19 u10
  exact c2956 arg10 u2 u21 u20 u18 u16 u17 u14 u15 u13 u5 u4 u3 u6 u7 arg11 arg12

private theorem r3860 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c3857 : C3857 P)
    (c28 : C28 P)
    (c23 : C23 P)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c1886 : C1886 P)
    (c1882 : C1882 P)
    (c1865 : C1865 P)
    (c1861 : C1861 P)
    (c11 : C11 P)
    (c6 : C6 P)
    (c1846 : C1846 P)
    (c1841 : C1841 P)
    (c1826 : C1826 P)
    (c1816 : C1816 P)
    (c15 : C15 P)
    (c43 : C43 P)
    (c1903 : C1903 P)
    (c3019 : C3019 P)
    (c2960 : C2960 P)
    (c50 : C50 P)
    (c1915 : C1915 P)
    (c1922 : C1922 P)
    (c1933 : C1933 P)
    (c1938 : C1938 P)
    (c1949 : C1949 P)
    (c1954 : C1954 P)
    (c1963 : C1963 P)
    (c1966 : C1966 P)
    (c1979 : C1979 P)
    (c3859 : C3859 P)
    (c3835 : C3835 P)
    (c3837 : C3837 P)
    (c3858 : C3858 P)
    : C3860 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : ¬ P 14 := fun opp => c3857 opp arg1 arg2
  have u2 : ¬ P 13 := fun opp => c28 opp u1
  have u3 : ¬ P 11 := fun opp => c23 opp arg1
  have u4 : P 31 := Classical.byContradiction fun opp => c52 arg2 opp
  have u5 : ¬ P 8 := fun opp => c3850 opp u4
  have u6 : ¬ P 6 := fun opp => c13 opp u5
  have u7 : ¬ P 181 := fun opp => c1886 opp arg2 u6
  have u8 : ¬ P 182 := fun opp => c1882 opp arg2 u6
  have u9 : ¬ P 185 := fun opp => c1865 opp arg2 u6
  have u10 : ¬ P 186 := fun opp => c1861 opp arg2 u6
  have u11 : ¬ P 5 := fun opp => c11 opp u6
  have u12 : ¬ P 3 := fun opp => c6 opp u6
  have u13 : ¬ P 189 := fun opp => c1846 opp arg2 u5
  have u14 : ¬ P 190 := fun opp => c1841 opp arg2 u5
  have u15 : ¬ P 193 := fun opp => c1826 opp arg2 u5
  have u16 : ¬ P 194 := fun opp => c1816 opp arg2 u5
  have u17 : ¬ P 7 := fun opp => c15 opp u5
  have u18 : ¬ P 21 := fun opp => c43 opp arg0
  have u19 : ¬ P 177 := fun opp => c1903 opp u4 arg0
  have u20 : P 17 := Classical.byContradiction fun opp => c3019 opp u19 u7 u8 u9 u10 u13 u14 u15 u16 u4 u0 u5
  have u21 : P 26 := Classical.byContradiction fun opp => c2960 opp u20
  have u22 : P 30 := Classical.byContradiction fun opp => c50 u21 opp
  have u23 : ¬ P 174 := fun opp => c1915 opp u21 u17
  have u24 : ¬ P 173 := fun opp => c1922 opp u21 u17
  have u25 : ¬ P 170 := fun opp => c1933 opp u21 u17
  have u26 : ¬ P 169 := fun opp => c1938 opp u21 u17
  have u27 : ¬ P 166 := fun opp => c1949 opp u21 u11
  have u28 : ¬ P 165 := fun opp => c1954 opp u21 u11
  have u29 : ¬ P 162 := fun opp => c1963 opp u21 u11
  have u30 : ¬ P 161 := fun opp => c1966 opp u21 u11
  have u31 : ¬ P 157 := fun opp => c1979 opp u22 u18
  have u32 : P 16 := Classical.byContradiction fun opp => c3859 opp u31 u30 u29 u28 u27 u26 u25 u24 u23 u22 u2 u3 u5
  have u33 : P 24 := Classical.byContradiction fun opp => c3835 opp u32 u20 u21 arg0 u5
  have u34 : P 9 := Classical.byContradiction fun opp => c3837 u33 opp arg0 u12
  exact c3858 u33 u34 arg0 u1 arg2

private theorem r3861 (P : Nat → Prop)
    (c3797 : C3797 P)
    (c44 : C44 P)
    (c1097 : C1097 P)
    (c52 : C52 P)
    (c1083 : C1083 P)
    (c1112 : C1112 P)
    (c1086 : C1086 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c1886 : C1886 P)
    (c1882 : C1882 P)
    (c1865 : C1865 P)
    (c1861 : C1861 P)
    (c1846 : C1846 P)
    (c1841 : C1841 P)
    (c1826 : C1826 P)
    (c1816 : C1816 P)
    (c41 : C41 P)
    (c3853 : C3853 P)
    (c2137 : C2137 P)
    (c2960 : C2960 P)
    (c3023 : C3023 P)
    : C3861 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 10 := fun opp => c3797 opp
  have u1 : P 24 := Classical.byContradiction fun opp => c44 arg1 opp
  have u2 : ¬ P 367 := fun opp => c1097 opp arg2 u1
  have u3 : P 31 := Classical.byContradiction fun opp => c52 arg2 opp
  have u4 : ¬ P 372 := fun opp => c1083 opp u3 arg1
  have u5 : ¬ P 363 := fun opp => c1112 opp arg2 arg1
  have u6 : ¬ P 371 := fun opp => c1086 opp arg2 arg1
  have u7 : ¬ P 8 := fun opp => c3850 opp u3
  have u8 : ¬ P 6 := fun opp => c13 opp u7
  have u9 : ¬ P 181 := fun opp => c1886 opp arg2 u8
  have u10 : ¬ P 182 := fun opp => c1882 opp arg2 u8
  have u11 : ¬ P 185 := fun opp => c1865 opp arg2 u8
  have u12 : ¬ P 186 := fun opp => c1861 opp arg2 u8
  have u13 : ¬ P 189 := fun opp => c1846 opp arg2 u7
  have u14 : ¬ P 190 := fun opp => c1841 opp arg2 u7
  have u15 : ¬ P 193 := fun opp => c1826 opp arg2 u7
  have u16 : ¬ P 194 := fun opp => c1816 opp arg2 u7
  have u17 : ¬ P 20 := fun opp => c41 opp arg0
  have u18 : ¬ P 26 := fun opp => c3853 arg0 u4 u5 u6 arg1 opp u2 u1
  have u19 : ¬ P 117 := fun opp => c2137 opp arg2 u17
  have u20 : ¬ P 17 := fun opp => c2960 u18 opp
  exact c3023 u20 u19 u0 u9 u10 u11 u12 u13 u14 u15 u16 u7 u3

private theorem r3862 (P : Nat → Prop)
    (c3804 : C3804 P)
    (c3797 : C3797 P)
    (c3798 : C3798 P)
    (c3801 : C3801 P)
    (c3807 : C3807 P)
    (c3810 : C3810 P)
    (c3806 : C3806 P)
    (c3803 : C3803 P)
    (c3808 : C3808 P)
    (c3800 : C3800 P)
    (c3799 : C3799 P)
    (c3805 : C3805 P)
    (c3809 : C3809 P)
    (c3802 : C3802 P)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c11 : C11 P)
    (c2349 : C2349 P)
    (c2333 : C2333 P)
    (c6 : C6 P)
    (c5 : C5 P)
    (c2347 : C2347 P)
    (c2331 : C2331 P)
    (c15 : C15 P)
    (c23 : C23 P)
    (c2292 : C2292 P)
    (c2308 : C2308 P)
    (c2310 : C2310 P)
    (c2323 : C2323 P)
    (c2994 : C2994 P)
    (c2995 : C2995 P)
    (c2996 : C2996 P)
    (c2294 : C2294 P)
    (c2321 : C2321 P)
    (c3857 : C3857 P)
    (c28 : C28 P)
    (c3770 : C3770 P)
    (c3860 : C3860 P)
    (c44 : C44 P)
    (c2823 : C2823 P)
    (c3848 : C3848 P)
    (c2222 : C2222 P)
    (c2228 : C2228 P)
    (c2203 : C2203 P)
    (c2211 : C2211 P)
    (c2241 : C2241 P)
    (c2245 : C2245 P)
    (c2256 : C2256 P)
    (c2260 : C2260 P)
    (c2821 : C2821 P)
    (c3861 : C3861 P)
    (c42 : C42 P)
    (c2312 : C2312 P)
    (c2297 : C2297 P)
    (c2283 : C2283 P)
    (c2289 : C2289 P)
    (c3187 : C3187 P)
    (c3854 : C3854 P)
    (c2340 : C2340 P)
    (c2342 : C2342 P)
    (c2350 : C2350 P)
    (c2352 : C2352 P)
    (c2358 : C2358 P)
    (c2361 : C2361 P)
    (c2371 : C2371 P)
    (c2380 : C2380 P)
    (c61 : C61 P)
    : C3862 P := by
  intro arg0 arg1
  have u0 : ¬ P 0 := fun opp => c3804 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  have u2 : ¬ P 4 := fun opp => c3798 opp
  have u3 : ¬ P 1 := fun opp => c3801 opp
  have u4 : ¬ P 47 := fun opp => c3807 opp
  have u5 : ¬ P 35 := fun opp => c3810 opp
  have u6 : ¬ P 44 := fun opp => c3806 opp
  have u7 : ¬ P 36 := fun opp => c3803 opp
  have u8 : ¬ P 43 := fun opp => c3808 opp
  have u9 : ¬ P 48 := fun opp => c3800 opp
  have u10 : ¬ P 52 := fun opp => c3799 opp
  have u11 : ¬ P 51 := fun opp => c3805 opp
  have u12 : ¬ P 39 := fun opp => c3809 opp
  have u13 : ¬ P 40 := fun opp => c3802 opp
  have u14 : P 31 := Classical.byContradiction fun opp => c52 arg1 opp
  have u15 : ¬ P 8 := fun opp => c3850 opp u14
  have u16 : ¬ P 6 := fun opp => c13 opp u15
  have u17 : ¬ P 5 := fun opp => c11 opp u16
  have u18 : ¬ P 55 := fun opp => c2349 opp u0 u17
  have u19 : ¬ P 59 := fun opp => c2333 opp u0 u17
  have u20 : ¬ P 3 := fun opp => c6 opp u16
  have u21 : ¬ P 2 := fun opp => c5 opp u20
  have u22 : ¬ P 56 := fun opp => c2347 opp u21 u17
  have u23 : ¬ P 60 := fun opp => c2331 opp u21 u17
  have u24 : ¬ P 7 := fun opp => c15 opp u15
  have u25 : ¬ P 11 := fun opp => c23 opp arg0
  have u26 : ¬ P 72 := fun opp => c2292 opp u17 u25
  have u27 : ¬ P 68 := fun opp => c2308 opp u17 u25
  have u28 : ¬ P 67 := fun opp => c2310 opp u0 u25
  have u29 : ¬ P 63 := fun opp => c2323 opp u0 u25
  have u30 : ¬ P 61 := fun opp => c2994 opp u25 u0 u21 u17
  have u31 : ¬ P 65 := fun opp => c2995 opp u25 u0 u21 u17
  have u32 : ¬ P 69 := fun opp => c2996 opp u25 u0 u21 u17
  have u33 : ¬ P 71 := fun opp => c2294 opp u21 u25
  have u34 : ¬ P 64 := fun opp => c2321 opp u21 u25
  have u35 : ¬ P 14 := fun opp => c3857 opp arg0 arg1
  have u36 : ¬ P 13 := fun opp => c28 opp u35
  have u37 : ¬ P 58 := fun opp => c3770 u36 u1 opp
  have u38 : P 22 := Classical.byContradiction fun opp => c3860 opp arg0 arg1
  have u39 : P 24 := Classical.byContradiction fun opp => c44 u38 opp
  have u40 : ¬ P 42 := fun opp => c2823 opp u38 u20 u15
  have u41 : ¬ P 9 := fun opp => c3848 arg0 u38 opp
  have u42 : ¬ P 90 := fun opp => c2222 opp u38 u16
  have u43 : ¬ P 89 := fun opp => c2228 opp u38 u16
  have u44 : ¬ P 94 := fun opp => c2203 opp u38 u16
  have u45 : ¬ P 93 := fun opp => c2211 opp u38 u16
  have u46 : ¬ P 86 := fun opp => c2241 opp u38 u20
  have u47 : ¬ P 85 := fun opp => c2245 opp u38 u20
  have u48 : ¬ P 82 := fun opp => c2256 opp u38 u20
  have u49 : ¬ P 81 := fun opp => c2260 opp u38 u20
  have u50 : ¬ P 46 := fun opp => c2821 opp u38 u20 u35
  have u51 : P 21 := Classical.byContradiction fun opp => c3861 opp u38 arg1
  have u52 : P 23 := Classical.byContradiction fun opp => c42 u51 opp
  have u53 : ¬ P 66 := fun opp => c2312 opp u51 u21
  have u54 : ¬ P 70 := fun opp => c2297 opp u51 u17
  have u55 : ¬ P 74 := fun opp => c2283 opp u51 u17
  have u56 : ¬ P 73 := fun opp => c2289 opp u51 u17
  have u57 : P 57 := Classical.byContradiction fun opp => c3187 u26 u29 u30 opp u32 u27 u22 u23 u19 u31 u55 u18 u28 u53 u54 u33 u34 u37 u56
  have u58 : P 20 := Classical.byContradiction fun opp => c3854 opp u56 u55 u54 u53 u49 u48 u47 u46 u45 u44 u43 u42 u41 u52 u39 arg0 u16
  have u59 : ¬ P 38 := fun opp => c2340 u57 opp u24
  have u60 : ¬ P 37 := fun opp => c2342 u57 opp u24
  have u61 : ¬ P 54 := fun opp => c2350 opp u58 u2
  have u62 : ¬ P 53 := fun opp => c2352 opp u58 u2
  have u63 : ¬ P 50 := fun opp => c2358 opp u58 u2
  have u64 : ¬ P 49 := fun opp => c2361 opp u58 u2
  have u65 : ¬ P 45 := fun opp => c2371 opp u58 u3
  have u66 : ¬ P 41 := fun opp => c2380 opp u58 u3
  exact c61 u5 u7 u60 u59 u12 u13 u66 u40 u8 u6 u65 u50 u4 u9 u64 u63 u11 u10 u62 u61

private theorem r3863 (P : Nat → Prop)
    (c52 : C52 P)
    (c3850 : C3850 P)
    (c13 : C13 P)
    (c6 : C6 P)
    (c3862 : C3862 P)
    (c24 : C24 P)
    (c25 : C25 P)
    (c3847 : C3847 P)
    (c2603 : C2603 P)
    : C3863 P := by
  intro arg0
  have u0 : P 31 := Classical.byContradiction fun opp => c52 arg0 opp
  have u1 : ¬ P 8 := fun opp => c3850 opp u0
  have u2 : ¬ P 6 := fun opp => c13 opp u1
  have u3 : ¬ P 3 := fun opp => c6 opp u2
  have u4 : P 12 := Classical.byContradiction fun opp => c3862 opp arg0
  have u5 : P 22 := Classical.byContradiction fun opp => c24 u4 opp
  have u6 : P 14 := Classical.byContradiction fun opp => c25 u4 opp
  have u7 : P 274 := Classical.byContradiction fun opp => c3847 u4 opp u6 u0
  exact c2603 u7 u5 u3 u1

private theorem r3864 (P : Nat → Prop)
    (c3863 : C3863 P)
    (c36 : C36 P)
    : C3864 P := by
  intro arg0
  have u0 : ¬ P 27 := fun opp => c3863 opp
  exact c36 arg0 u0

private theorem r3865 (P : Nat → Prop)
    (c3863 : C3863 P)
    (c47 : C47 P)
    : C3865 P := by
  intro arg0
  have u0 : ¬ P 27 := fun opp => c3863 opp
  exact c47 arg0 u0

private theorem r3866 (P : Nat → Prop)
    (c3863 : C3863 P)
    (c51 : C51 P)
    : C3866 P := by
  intro arg0
  have u0 : ¬ P 27 := fun opp => c3863 opp
  exact c51 arg0 u0

private theorem r3873 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c30 : C30 P)
    : C3873 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c30 arg0 u0

private theorem r3874 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c35 : C35 P)
    : C3874 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c35 arg0 u0

private theorem r3875 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3415 : C3415 P)
    : C3875 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3415 arg0 u0

private theorem r3876 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3419 : C3419 P)
    : C3876 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3419 arg0 u0

private theorem r3877 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3422 : C3422 P)
    : C3877 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3422 arg0 u0

private theorem r3878 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3427 : C3427 P)
    : C3878 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3427 arg0 u0

private theorem r3879 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c2953 : C2953 P)
    : C3879 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c2953 u0 arg0

private theorem r3880 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3408 : C3408 P)
    : C3880 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3408 arg0 u0

private theorem r3881 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3410 : C3410 P)
    : C3881 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3410 arg0 u0

private theorem r3882 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3403 : C3403 P)
    : C3882 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  exact c3403 arg0 u0

private theorem r3883 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3873 : C3873 P)
    (c1504 : C1504 P)
    : C3883 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  exact c1504 arg0 u1 u0

private theorem r3884 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3873 : C3873 P)
    (c1518 : C1518 P)
    : C3884 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  have u1 : ¬ P 14 := fun opp => c3873 opp
  exact c1518 arg0 u1 u0

private theorem r3887 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3797 : C3797 P)
    (c1520 : C1520 P)
    : C3887 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1520 arg0 u1 u0

private theorem r3888 (P : Nat → Prop)
    (c3864 : C3864 P)
    (c3797 : C3797 P)
    (c1532 : C1532 P)
    : C3888 P := by
  intro arg0
  have u0 : ¬ P 17 := fun opp => c3864 opp
  have u1 : ¬ P 10 := fun opp => c3797 opp
  exact c1532 arg0 u1 u0

private theorem r3889 (P : Nat → Prop)
    (c3865 : C3865 P)
    (c44 : C44 P)
    : C3889 P := by
  intro arg0
  have u0 : ¬ P 24 := fun opp => c3865 opp
  exact c44 arg0 u0

private theorem r3890 (P : Nat → Prop)
    (c3865 : C3865 P)
    (c46 : C46 P)
    : C3890 P := by
  intro arg0
  have u0 : ¬ P 24 := fun opp => c3865 opp
  exact c46 arg0 u0

private theorem r3899 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c16 : C16 P)
    : C3899 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c16 arg0 u0

private theorem r3900 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c25 : C25 P)
    : C3900 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c25 arg0 u0

private theorem r3901 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c28 : C28 P)
    : C3901 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c28 arg0 u0

private theorem r3902 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3441 : C3441 P)
    : C3902 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c3441 arg0 u0

private theorem r3903 (P : Nat → Prop)
    (c3873 : C3873 P)
    (c3445 : C3445 P)
    : C3903 P := by
  intro arg0
  have u0 : ¬ P 14 := fun opp => c3873 opp
  exact c3445 arg0 u0

theorem deriveD15 (P : Nat → Prop)
    (hB0 : B0 P)
    (hB1 : B1 P)
    (hB2 : B2 P)
    (hB21 : B21 P)
    (hB24 : B24 P)
    (hB33 : B33 P)
    (hB34 : B34 P)
    (hB35 : B35 P)
    (hB36 : B36 P)
    (hB37 : B37 P)
    (hB40 : B40 P)
    (hB41 : B41 P)
    (hB42 : B42 P)
    (hB43 : B43 P)
    (hB47 : B47 P)
    (hB48 : B48 P)
    (hB49 : B49 P)
    (hB50 : B50 P)
    (hB51 : B51 P)
    (hB52 : B52 P)
    (hB54 : B54 P)
    (hB57 : B57 P)
    (hB62 : B62 P)
    (hD1 : D1 P)
    (hD10 : D10 P)
    (hD11 : D11 P)
    (hD13 : D13 P)
    (hD14 : D14 P)
    (hD2 : D2 P)
    (hD3 : D3 P)
    (hD7 : D7 P)
    (hD9 : D9 P)
    : D15 P := by
  have c3856 := r3856 P hD14.c3804 hD13.c3798 hD14.c3801 hD14.c3807 hD14.c3810 hD14.c3806 hD14.c3803 hD14.c3808 hD13.c3800 hD13.c3799 hD14.c3805 hD14.c3809 hD14.c3802 hB1.c52 hD14.c3850 hD14.c3852 hB0.c26 hB0.c30 hD1.c2960 hB0.c29 hB24.c1097 hB0.c13 hB0.c6 hB0.c5 hB0.c23 hB51.c2321 hB50.c2294 hB0.c11 hD2.c2996 hD2.c2995 hD2.c2994 hB51.c2323 hB51.c2310 hB51.c2308 hB50.c2292 hB50.c2251 hB49.c2217 hB50.c2253 hB49.c2238 hB49.c2235 hB49.c2214 hB52.c2349 hB51.c2333 hB52.c2347 hB51.c2331 hB50.c2281 hB50.c2265 hB50.c2279 hB50.c2263 hB0.c15 hB62.c2823 hB24.c1086 hB24.c1112 hB24.c1083 hD14.c3848 hB49.c2222 hB49.c2228 hB48.c2203 hB49.c2211 hB49.c2241 hB49.c2245 hB50.c2256 hB50.c2260 hD14.c3853 hB51.c2312 hB51.c2297 hB50.c2283 hB50.c2289 hD14.c3854 hB52.c2350 hB52.c2352 hB52.c2358 hB52.c2361 hB52.c2368 hB52.c2371 hB52.c2380 hD14.c3855 hB2.c123 hB50.c2272 hB50.c2273 hD7.c3187 hB1.c61 hB52.c2342
  have c3857 := r3857 P hD13.c3797 hD13.c3798 hD14.c3801 hD14.c3804 hB0.c23 hB1.c52 hD14.c3850 hB0.c13 hB0.c6 hB0.c5 hB0.c11 hB0.c15 hB0.c29 hB0.c30 hD1.c2960 hB1.c50 hD14.c3852 hB0.c26 hB0.c27 c3856 hB0.c43 hD14.c3837 hB0.c41 hD9.c3339
  have c3858 := r3858 P hD13.c3797 hB1.c52 hD14.c3850 hB0.c13 hB0.c6 hB54.c2435 hB0.c43 hB0.c41 hB41.c1882 hB41.c1846 hB40.c1826 hB41.c1865 hB40.c1816 hB41.c1861 hB40.c1841 hB41.c1886 hB42.c1903 hD3.c3019 hD1.c2960 hB48.c2195 hB21.c960 hB47.c2137 hB0.c5 hD3.c3025 hD14.c3831 hB48.c2186 hD9.c3375
  have c3859 := r3859 P hD13.c3797 hD13.c3798 hB34.c1572 hB35.c1589 hB36.c1626 hB35.c1605 hB37.c1669 hB36.c1643 hB0.c13 hB0.c6 hB0.c5 hB0.c11 hB0.c15 hB35.c1582 hB35.c1598 hB35.c1584 hB35.c1618 hB35.c1600 hB35.c1620 hD1.c2961 hB36.c1646 hB36.c1657 hD1.c2956
  have c3860 := r3860 P hD13.c3797 c3857 hB0.c28 hB0.c23 hB1.c52 hD14.c3850 hB0.c13 hB41.c1886 hB41.c1882 hB41.c1865 hB41.c1861 hB0.c11 hB0.c6 hB41.c1846 hB40.c1841 hB40.c1826 hB40.c1816 hB0.c15 hB0.c43 hB42.c1903 hD3.c3019 hD1.c2960 hB1.c50 hB42.c1915 hB42.c1922 hB42.c1933 hB43.c1938 hB43.c1949 hB43.c1954 hB43.c1963 hB43.c1966 hB43.c1979 c3859 hD14.c3835 hD14.c3837 c3858
  have c3861 := r3861 P hD13.c3797 hB0.c44 hB24.c1097 hB1.c52 hB24.c1083 hB24.c1112 hB24.c1086 hD14.c3850 hB0.c13 hB41.c1886 hB41.c1882 hB41.c1865 hB41.c1861 hB41.c1846 hB40.c1841 hB40.c1826 hB40.c1816 hB0.c41 hD14.c3853 hB47.c2137 hD1.c2960 hD3.c3023
  have c3862 := r3862 P hD14.c3804 hD13.c3797 hD13.c3798 hD14.c3801 hD14.c3807 hD14.c3810 hD14.c3806 hD14.c3803 hD14.c3808 hD13.c3800 hD13.c3799 hD14.c3805 hD14.c3809 hD14.c3802 hB1.c52 hD14.c3850 hB0.c13 hB0.c11 hB52.c2349 hB51.c2333 hB0.c6 hB0.c5 hB52.c2347 hB51.c2331 hB0.c15 hB0.c23 hB50.c2292 hB51.c2308 hB51.c2310 hB51.c2323 hD2.c2994 hD2.c2995 hD2.c2996 hB50.c2294 hB51.c2321 c3857 hB0.c28 hD13.c3770 c3860 hB0.c44 hB62.c2823 hD14.c3848 hB49.c2222 hB49.c2228 hB48.c2203 hB49.c2211 hB49.c2241 hB49.c2245 hB50.c2256 hB50.c2260 hB62.c2821 c3861 hB0.c42 hB51.c2312 hB51.c2297 hB50.c2283 hB50.c2289 hD7.c3187 hD14.c3854 hB51.c2340 hB52.c2342 hB52.c2350 hB52.c2352 hB52.c2358 hB52.c2361 hB52.c2371 hB52.c2380 hB1.c61
  have c3863 := r3863 P hB1.c52 hD14.c3850 hB0.c13 hB0.c6 c3862 hB0.c24 hB0.c25 hD14.c3847 hB57.c2603
  have c3864 := r3864 P c3863 hB0.c36
  have c3865 := r3865 P c3863 hB1.c47
  have c3866 := r3866 P c3863 hB1.c51
  have c3873 := r3873 P c3864 hB0.c30
  have c3874 := r3874 P c3864 hB0.c35
  have c3875 := r3875 P c3864 hD10.c3415
  have c3876 := r3876 P c3864 hD10.c3419
  have c3877 := r3877 P c3864 hD10.c3422
  have c3878 := r3878 P c3864 hD10.c3427
  have c3879 := r3879 P c3864 hD1.c2953
  have c3880 := r3880 P c3864 hD10.c3408
  have c3881 := r3881 P c3864 hD10.c3410
  have c3882 := r3882 P c3864 hD10.c3403
  have c3883 := r3883 P c3864 c3873 hB33.c1504
  have c3884 := r3884 P c3864 c3873 hB33.c1518
  have c3887 := r3887 P c3864 hD13.c3797 hB33.c1520
  have c3888 := r3888 P c3864 hD13.c3797 hB34.c1532
  have c3889 := r3889 P c3865 hB0.c44
  have c3890 := r3890 P c3865 hB1.c46
  have c3899 := r3899 P c3873 hB0.c16
  have c3900 := r3900 P c3873 hB0.c25
  have c3901 := r3901 P c3873 hB0.c28
  have c3902 := r3902 P c3873 hD10.c3441
  have c3903 := r3903 P c3873 hD11.c3445
  exact ⟨c3856, c3857, c3858, c3859, c3860, c3861, c3862, c3863, c3864, c3865, c3866, c3873, c3874, c3875, c3876, c3877, c3878, c3879, c3880, c3881, c3882, c3883, c3884, c3887, c3888, c3889, c3890, c3899, c3900, c3901, c3902, c3903⟩
end E827Upper.Ordinary.RUP
