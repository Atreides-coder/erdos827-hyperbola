module

public import Proof.HardSAT34293612544Part2

@[expose] public section

namespace E827Hard.M34293612544
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem rup26802 (P : Nat → Prop)
    (cl18686 : C18686 P)
    (cl18673 : C18673 P)
    (cl25650 : C25650 P)
    (cl24971 : C24971 P)
    (cl25648 : C25648 P)
    (cl25652 : C25652 P)
    (cl25646 : C25646 P)
    (cl25685 : C25685 P)
    (cl25687 : C25687 P)
    (cl25728 : C25728 P)
    (cl25004 : C25004 P)
    (cl25005 : C25005 P)
    (cl25082 : C25082 P)
    (cl25083 : C25083 P)
    (cl24996 : C24996 P)
    (cl24997 : C24997 P)
    (cl23359 : C23359 P)
    (cl24681 : C24681 P)
    (cl23361 : C23361 P)
    (cl24683 : C24683 P)
    (cl25047 : C25047 P)
    (cl25059 : C25059 P)
    (cl25372 : C25372 P)
    (cl25371 : C25371 P)
    (cl25183 : C25183 P)
    (cl25182 : C25182 P)
    (cl25526 : C25526 P)
    (cl25498 : C25498 P)
    (cl24923 : C24923 P)
    (cl25368 : C25368 P)
    (cl25364 : C25364 P)
    (cl25358 : C25358 P)
    (cl24878 : C24878 P)
    (cl25238 : C25238 P)
    (cl18683 : C18683 P)
    (cl25043 : C25043 P)
    (cl25117 : C25117 P)
    (cl25149 : C25149 P)
    (cl25346 : C25346 P)
    (cl25039 : C25039 P)
    (cl25055 : C25055 P)
    (cl25409 : C25409 P)
    (cl25232 : C25232 P)
    (cl25036 : C25036 P)
    (cl25226 : C25226 P)
    (cl25121 : C25121 P)
    (cl24945 : C24945 P)
    (cl24958 : C24958 P)
    (cl24900 : C24900 P)
    (cl18685 : C18685 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl26800 : C26800 P)
    (cl18704 : C18704 P)
    (cl25194 : C25194 P)
    (cl25391 : C25391 P)
    (cl13446 : C13446 P)
    (cl13448 : C13448 P)
    (cl25272 : C25272 P)
    (cl13491 : C13491 P)
    (cl13493 : C13493 P)
    (cl26799 : C26799 P)
    (cl24913 : C24913 P)
    (cl13536 : C13536 P)
    (cl13538 : C13538 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13458 : C13458 P)
    (cl24887 : C24887 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl13457 : C13457 P)
    (cl24927 : C24927 P)
    (cl15827 : C15827 P)
    (cl15830 : C15830 P)
    (cl18758 : C18758 P)
    (cl16236 : C16236 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl16378 : C16378 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl16438 : C16438 P)
    (cl16400 : C16400 P)
    (cl16398 : C16398 P)
    (cl16397 : C16397 P)
    (cl25090 : C25090 P)
    (cl15737 : C15737 P)
    (cl15740 : C15740 P)
    (cl25021 : C25021 P)
    (cl16281 : C16281 P)
    (cl25168 : C25168 P)
    (cl15782 : C15782 P)
    (cl15785 : C15785 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl26794 : C26794 P)
    (cl13796 : C13796 P)
    (cl13801 : C13801 P)
    (cl13793 : C13793 P)
    (cl26785 : C26785 P)
    (cl18728 : C18728 P)
    (cl25022 : C25022 P)
    (cl16444 : C16444 P)
    (cl16445 : C16445 P)
    (cl18715 : C18715 P)
    (cl18716 : C18716 P)
    (cl16327 : C16327 P)
    (cl1795 : C1795 P)
    (cl1800 : C1800 P)
    (cl10627 : C10627 P)
    (cl1810 : C1810 P)
    (cl10639 : C10639 P)
    (cl10636 : C10636 P)
    (cl25473 : C25473 P)
    (cl15726 : C15726 P)
    (cl15728 : C15728 P)
    (cl26801 : C26801 P)
    (cl15771 : C15771 P)
    (cl15773 : C15773 P)
    (cl15880 : C15880 P)
    (cl15818 : C15818 P)
    (cl15816 : C15816 P)
    (cl25551 : C25551 P)
    (cl25592 : C25592 P)
    (cl25590 : C25590 P)
    (cl16217 : C16217 P)
    (cl16262 : C16262 P)
    (cl16307 : C16307 P)
    (cl16220 : C16220 P)
    (cl16265 : C16265 P)
    (cl16310 : C16310 P)
    (cl16372 : C16372 P)
    : C26802 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u1 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u2 : ¬ P 7967 := fun opp => cl25650 opp
  have u3 : ¬ P 7968 := fun opp => cl24971 opp
  have u4 : ¬ P 7970 := fun opp => cl25648 opp
  have u5 : ¬ P 7963 := fun opp => cl25652 opp
  have u6 : ¬ P 7974 := fun opp => cl25646 opp
  have u7 : ¬ P 7972 := fun opp => cl25685 opp
  have u8 : ¬ P 7965 := fun opp => cl25687 opp
  have u9 : ¬ P 7975 := fun opp => cl25728 opp
  have u10 : ¬ P 7981 := fun opp => cl25004 opp
  have u11 : ¬ P 7982 := fun opp => cl25005 opp
  have u12 : ¬ P 7988 := fun opp => cl25082 opp
  have u13 : ¬ P 7989 := fun opp => cl25083 opp
  have u14 : ¬ P 7995 := fun opp => cl24996 opp
  have u15 : ¬ P 7996 := fun opp => cl24997 opp
  have u16 : P 4174 := Classical.byContradiction fun opp => cl23359 opp
  have u17 : P 7118 := Classical.byContradiction fun opp => cl24681 opp
  have u18 : P 4179 := Classical.byContradiction fun opp => cl23361 opp
  have u19 : P 7122 := Classical.byContradiction fun opp => cl24683 opp
  have u20 : ¬ P 8331 := fun opp => cl25047 opp
  have u21 : ¬ P 8330 := fun opp => cl25059 opp
  have u22 : ¬ P 8324 := fun opp => cl25372 opp
  have u23 : ¬ P 8323 := fun opp => cl25371 opp
  have u24 : ¬ P 8317 := fun opp => cl25183 opp
  have u25 : ¬ P 8316 := fun opp => cl25182 opp
  have u26 : ¬ P 8309 := fun opp => cl25526 opp
  have u27 : ¬ P 8307 := fun opp => cl25498 opp
  have u28 : ¬ P 8310 := fun opp => cl24923 opp
  have u29 : ¬ P 8305 := fun opp => cl25368 opp
  have u30 : ¬ P 8300 := fun opp => cl25364 opp
  have u31 : ¬ P 8302 := fun opp => cl25358 opp
  have u32 : ¬ P 8303 := fun opp => cl24878 opp
  have u33 : ¬ P 8298 := fun opp => cl25238 opp
  have u34 : P 8332 := Classical.byContradiction fun opp => cl18683 opp
  have u35 : ¬ P 8403 := fun opp => cl25043 opp
  have u36 : ¬ P 8402 := fun opp => cl25117 opp
  have u37 : ¬ P 8396 := fun opp => cl25149 opp
  have u38 : ¬ P 8395 := fun opp => cl25346 opp
  have u39 : ¬ P 8389 := fun opp => cl25039 opp
  have u40 : ¬ P 8388 := fun opp => cl25055 opp
  have u41 : ¬ P 8381 := fun opp => cl25409 opp
  have u42 : ¬ P 8379 := fun opp => cl25232 opp
  have u43 : ¬ P 8382 := fun opp => cl25036 opp
  have u44 : ¬ P 8374 := fun opp => cl25226 opp
  have u45 : ¬ P 8372 := fun opp => cl25121 opp
  have u46 : ¬ P 8377 := fun opp => cl24945 opp
  have u47 : ¬ P 8375 := fun opp => cl24958 opp
  have u48 : ¬ P 8370 := fun opp => cl24900 opp
  have u49 : P 8404 := Classical.byContradiction fun opp => cl18685 opp
  have u50 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg4
  have u51 : ¬ P 7985 := fun opp => cl13502 opp u50
  have u52 : ¬ P 7986 := fun opp => cl13505 opp u51
  have u53 : P 2643 := Classical.byContradiction fun opp => cl26800 opp arg1 arg2 arg3 arg4
  have u54 : ¬ P 2642 := fun opp => cl18704 u53 opp
  have u55 : P 3097 := Classical.byContradiction fun opp => cl25194 u54 opp
  have u56 : P 2505 := Classical.byContradiction fun opp => cl25391 u55 opp
  have u57 : ¬ P 7976 := fun opp => cl13446 opp u56
  have u58 : ¬ P 7977 := fun opp => cl13448 opp u57
  have u59 : P 2537 := Classical.byContradiction fun opp => cl25272 u55 opp
  have u60 : ¬ P 7983 := fun opp => cl13491 opp u59
  have u61 : ¬ P 7984 := fun opp => cl13493 opp u60
  have u62 : ¬ P 7993 := fun opp => cl26799 opp arg4
  have u63 : P 2569 := Classical.byContradiction fun opp => cl24913 u55 opp
  have u64 : ¬ P 7990 := fun opp => cl13536 opp u63
  have u65 : ¬ P 7991 := fun opp => cl13538 opp u64
  have u66 : P 7979 := Classical.byContradiction fun opp => cl13600 u1 u5 u8 u2 u3 u4 u7 u6 u9 u58 opp u10 u11 u61 u52 u12 u13 u65 u62 u14 u15
  have u67 : P 7978 := Classical.byContradiction fun opp => cl13460 u66 opp
  have u68 : ¬ P 2521 := fun opp => cl13458 u67 opp
  have u69 : P 2712 := Classical.byContradiction fun opp => cl24887 u68 opp
  have u70 : ¬ P 8014 := fun opp => cl13703 opp u69
  have u71 : ¬ P 8015 := fun opp => cl13706 opp u70
  have u72 : ¬ P 2520 := fun opp => cl13457 u67 opp
  have u73 : P 3476 := Classical.byContradiction fun opp => cl24927 u72 arg4 opp
  have u74 : ¬ P 8327 := fun opp => cl15827 opp u73
  have u75 : ¬ P 8328 := fun opp => cl15830 opp u74
  have u76 : ¬ P 3561 := fun opp => cl18758 opp u72 arg4 arg3
  have u77 : ¬ P 8386 := fun opp => cl16236 opp u76
  have u78 : ¬ P 8407 := fun opp => cl16385 opp arg2
  have u79 : ¬ P 8408 := fun opp => cl16388 opp u78
  have u80 : ¬ P 8406 := fun opp => cl16378 opp arg3
  have u81 : ¬ P 8411 := fun opp => cl16410 opp u53
  have u82 : ¬ P 8412 := fun opp => cl16412 opp u81
  have u83 : P 8410 := Classical.byContradiction fun opp => cl16438 u0 u80 u79 opp u82 arg1
  have u84 : P 8409 := Classical.byContradiction fun opp => cl16400 u83 opp
  have u85 : ¬ P 2801 := fun opp => cl16398 u84 opp
  have u86 : ¬ P 2800 := fun opp => cl16397 u84 opp
  have u87 : P 3496 := Classical.byContradiction fun opp => cl25090 arg4 arg3 opp
  have u88 : ¬ P 8313 := fun opp => cl15737 opp u87
  have u89 : ¬ P 8314 := fun opp => cl15740 opp u88
  have u90 : ¬ P 3497 := fun opp => cl25021 opp arg4 arg3
  have u91 : ¬ P 8393 := fun opp => cl16281 opp u90
  have u92 : P 3528 := Classical.byContradiction fun opp => cl25168 arg4 opp
  have u93 : ¬ P 8320 := fun opp => cl15782 opp u92
  have u94 : ¬ P 8321 := fun opp => cl15785 opp u93
  have u95 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg4
  have u96 : ¬ P 8021 := fun opp => cl13748 opp u95
  have u97 : ¬ P 8022 := fun opp => cl13751 opp u96
  have u98 : P 8029 := Classical.byContradiction fun opp => cl26794 arg0 u71 opp u97
  have u99 : P 8028 := Classical.byContradiction fun opp => cl13796 u98 opp
  have u100 : P 2595 := Classical.byContradiction fun opp => cl13801 u98 opp
  have u101 : ¬ P 2596 := fun opp => cl13793 u99 opp
  have u102 : P 8417 := Classical.byContradiction fun opp => cl26785 opp arg2 u80 arg1 u100 arg4
  have u103 : ¬ P 2974 := fun opp => cl18728 opp u101 u86
  have u104 : ¬ P 3409 := fun opp => cl25022 opp u101 arg4
  have u105 : P 3371 := Classical.byContradiction fun opp => cl16444 u102 opp
  have u106 : P 3374 := Classical.byContradiction fun opp => cl16445 u102 opp
  have u107 : ¬ P 1644 := fun opp => cl18715 u106 opp u103
  have u108 : P 1645 := Classical.byContradiction fun opp => cl18716 u106 opp u103
  have u109 : ¬ P 8400 := fun opp => cl16327 opp u104
  have u110 : ¬ P 1647 := fun opp => cl1795 u16 u107 opp
  have u111 : ¬ P 4176 := fun opp => cl1800 opp u108
  have u112 : ¬ P 2010 := fun opp => cl10627 u17 opp u110
  have u113 : ¬ P 4177 := fun opp => cl1810 u18 u111 opp
  have u114 : ¬ P 7121 := fun opp => cl10639 u19 opp u113
  have u115 : P 2011 := Classical.byContradiction fun opp => cl10636 u114 u112 opp
  have u116 : P 3481 := Classical.byContradiction fun opp => cl25473 u106 u105 u115 arg0 u72 arg4 arg3 opp
  have u117 : ¬ P 8311 := fun opp => cl15726 opp u116
  have u118 : ¬ P 8312 := fun opp => cl15728 opp u117
  have u119 : P 3513 := Classical.byContradiction fun opp => cl26801 opp u109 u106 u105 u77 u68 u86 u91
  have u120 : ¬ P 8318 := fun opp => cl15771 opp u119
  have u121 : ¬ P 8319 := fun opp => cl15773 opp u120
  have u122 : P 8326 := Classical.byContradiction fun opp => cl15880 u34 u33 u30 u31 u32 u29 u27 u26 u28 u118 u89 u25 u24 u121 u94 u23 u22 opp u75 u21 u20
  have u123 : P 8325 := Classical.byContradiction fun opp => cl15818 u122 opp
  have u124 : ¬ P 3461 := fun opp => cl15816 u123 opp
  have u125 : P 3552 := Classical.byContradiction fun opp => cl25551 u106 u105 u115 arg0 u72 u101 u85 arg4 u124 opp
  have u126 : P 3490 := Classical.byContradiction fun opp => cl25592 u106 u105 u115 arg0 u72 u101 u85 arg4 u124 opp
  have u127 : P 3396 := Classical.byContradiction fun opp => cl25590 u106 u105 u115 arg0 u72 u101 u85 arg4 opp u124
  have u128 : ¬ P 8383 := fun opp => cl16217 opp u125
  have u129 : ¬ P 8390 := fun opp => cl16262 opp u126
  have u130 : ¬ P 8397 := fun opp => cl16307 opp u127
  have u131 : ¬ P 8384 := fun opp => cl16220 opp u128
  have u132 : ¬ P 8391 := fun opp => cl16265 opp u129
  have u133 : ¬ P 8398 := fun opp => cl16310 opp u130
  exact cl16372 u49 u48 u45 u44 u47 u46 u42 u41 u43 u131 u77 u40 u39 u132 u91 u38 u37 u133 u109 u36 u35

theorem rup26803 (P : Nat → Prop)
    (cl18686 : C18686 P)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl23359 : C23359 P)
    (cl24681 : C24681 P)
    (cl23361 : C23361 P)
    (cl24683 : C24683 P)
    (cl25047 : C25047 P)
    (cl25059 : C25059 P)
    (cl25372 : C25372 P)
    (cl25371 : C25371 P)
    (cl25183 : C25183 P)
    (cl25182 : C25182 P)
    (cl25526 : C25526 P)
    (cl25498 : C25498 P)
    (cl24923 : C24923 P)
    (cl25368 : C25368 P)
    (cl25364 : C25364 P)
    (cl25358 : C25358 P)
    (cl24878 : C24878 P)
    (cl25238 : C25238 P)
    (cl18683 : C18683 P)
    (cl25043 : C25043 P)
    (cl25117 : C25117 P)
    (cl25149 : C25149 P)
    (cl25346 : C25346 P)
    (cl25039 : C25039 P)
    (cl25055 : C25055 P)
    (cl25409 : C25409 P)
    (cl25232 : C25232 P)
    (cl25036 : C25036 P)
    (cl25226 : C25226 P)
    (cl25121 : C25121 P)
    (cl24945 : C24945 P)
    (cl24958 : C24958 P)
    (cl24900 : C24900 P)
    (cl18685 : C18685 P)
    (cl20861 : C20861 P)
    (cl24859 : C24859 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl25090 : C25090 P)
    (cl15737 : C15737 P)
    (cl15740 : C15740 P)
    (cl25021 : C25021 P)
    (cl16281 : C16281 P)
    (cl16378 : C16378 P)
    (cl15328 : C15328 P)
    (cl26799 : C26799 P)
    (cl25168 : C25168 P)
    (cl15782 : C15782 P)
    (cl15785 : C15785 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl26792 : C26792 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl26800 : C26800 P)
    (cl16410 : C16410 P)
    (cl18704 : C18704 P)
    (cl16412 : C16412 P)
    (cl25194 : C25194 P)
    (cl16438 : C16438 P)
    (cl24913 : C24913 P)
    (cl25272 : C25272 P)
    (cl25391 : C25391 P)
    (cl16400 : C16400 P)
    (cl13536 : C13536 P)
    (cl13491 : C13491 P)
    (cl13446 : C13446 P)
    (cl16397 : C16397 P)
    (cl16398 : C16398 P)
    (cl13538 : C13538 P)
    (cl13493 : C13493 P)
    (cl13448 : C13448 P)
    (cl24856 : C24856 P)
    (cl13600 : C13600 P)
    (cl16463 : C16463 P)
    (cl13460 : C13460 P)
    (cl16466 : C16466 P)
    (cl13457 : C13457 P)
    (cl13458 : C13458 P)
    (cl24927 : C24927 P)
    (cl18758 : C18758 P)
    (cl15827 : C15827 P)
    (cl16236 : C16236 P)
    (cl15830 : C15830 P)
    (cl26802 : C26802 P)
    (cl15371 : C15371 P)
    (cl15374 : C15374 P)
    (cl26773 : C26773 P)
    (cl18728 : C18728 P)
    (cl25022 : C25022 P)
    (cl25348 : C25348 P)
    (cl16327 : C16327 P)
    (cl16476 : C16476 P)
    (cl16478 : C16478 P)
    (cl16504 : C16504 P)
    (cl16444 : C16444 P)
    (cl16445 : C16445 P)
    (cl18760 : C18760 P)
    (cl18761 : C18761 P)
    (cl26801 : C26801 P)
    (cl1795 : C1795 P)
    (cl1800 : C1800 P)
    (cl15771 : C15771 P)
    (cl18690 : C18690 P)
    (cl10627 : C10627 P)
    (cl1810 : C1810 P)
    (cl15773 : C15773 P)
    (cl24864 : C24864 P)
    (cl10639 : C10639 P)
    (cl15726 : C15726 P)
    (cl10636 : C10636 P)
    (cl15728 : C15728 P)
    (cl15880 : C15880 P)
    (cl15818 : C15818 P)
    (cl15816 : C15816 P)
    (cl25631 : C25631 P)
    (cl25670 : C25670 P)
    (cl25700 : C25700 P)
    (cl16217 : C16217 P)
    (cl16262 : C16262 P)
    (cl16307 : C16307 P)
    (cl16220 : C16220 P)
    (cl16265 : C16265 P)
    (cl16310 : C16310 P)
    (cl16372 : C16372 P)
    : C26803 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u1 : ¬ P 7996 := fun opp => cl24997 opp
  have u2 : ¬ P 7995 := fun opp => cl24996 opp
  have u3 : ¬ P 7989 := fun opp => cl25083 opp
  have u4 : ¬ P 7988 := fun opp => cl25082 opp
  have u5 : ¬ P 7982 := fun opp => cl25005 opp
  have u6 : ¬ P 7981 := fun opp => cl25004 opp
  have u7 : ¬ P 7975 := fun opp => cl25728 opp
  have u8 : ¬ P 7965 := fun opp => cl25687 opp
  have u9 : ¬ P 7972 := fun opp => cl25685 opp
  have u10 : ¬ P 7974 := fun opp => cl25646 opp
  have u11 : ¬ P 7963 := fun opp => cl25652 opp
  have u12 : ¬ P 7970 := fun opp => cl25648 opp
  have u13 : ¬ P 7968 := fun opp => cl24971 opp
  have u14 : ¬ P 7967 := fun opp => cl25650 opp
  have u15 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u16 : ¬ P 8425 := fun opp => cl26757 opp
  have u17 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u18 : P 4174 := Classical.byContradiction fun opp => cl23359 opp
  have u19 : P 7118 := Classical.byContradiction fun opp => cl24681 opp
  have u20 : P 4179 := Classical.byContradiction fun opp => cl23361 opp
  have u21 : P 7122 := Classical.byContradiction fun opp => cl24683 opp
  have u22 : ¬ P 8331 := fun opp => cl25047 opp
  have u23 : ¬ P 8330 := fun opp => cl25059 opp
  have u24 : ¬ P 8324 := fun opp => cl25372 opp
  have u25 : ¬ P 8323 := fun opp => cl25371 opp
  have u26 : ¬ P 8317 := fun opp => cl25183 opp
  have u27 : ¬ P 8316 := fun opp => cl25182 opp
  have u28 : ¬ P 8309 := fun opp => cl25526 opp
  have u29 : ¬ P 8307 := fun opp => cl25498 opp
  have u30 : ¬ P 8310 := fun opp => cl24923 opp
  have u31 : ¬ P 8305 := fun opp => cl25368 opp
  have u32 : ¬ P 8300 := fun opp => cl25364 opp
  have u33 : ¬ P 8302 := fun opp => cl25358 opp
  have u34 : ¬ P 8303 := fun opp => cl24878 opp
  have u35 : ¬ P 8298 := fun opp => cl25238 opp
  have u36 : P 8332 := Classical.byContradiction fun opp => cl18683 opp
  have u37 : ¬ P 8403 := fun opp => cl25043 opp
  have u38 : ¬ P 8402 := fun opp => cl25117 opp
  have u39 : ¬ P 8396 := fun opp => cl25149 opp
  have u40 : ¬ P 8395 := fun opp => cl25346 opp
  have u41 : ¬ P 8389 := fun opp => cl25039 opp
  have u42 : ¬ P 8388 := fun opp => cl25055 opp
  have u43 : ¬ P 8381 := fun opp => cl25409 opp
  have u44 : ¬ P 8379 := fun opp => cl25232 opp
  have u45 : ¬ P 8382 := fun opp => cl25036 opp
  have u46 : ¬ P 8374 := fun opp => cl25226 opp
  have u47 : ¬ P 8372 := fun opp => cl25121 opp
  have u48 : ¬ P 8377 := fun opp => cl24945 opp
  have u49 : ¬ P 8375 := fun opp => cl24958 opp
  have u50 : ¬ P 8370 := fun opp => cl24900 opp
  have u51 : P 8404 := Classical.byContradiction fun opp => cl18685 opp
  have u52 : ¬ P 2927 := fun opp => cl20861 arg1 opp
  have u53 : P 3358 := Classical.byContradiction fun opp => cl24859 u52 opp
  have u54 : ¬ P 8418 := fun opp => cl16451 opp u53
  have u55 : ¬ P 8419 := fun opp => cl16454 opp u54
  have u56 : ¬ P 8407 := fun opp => cl16385 opp arg1
  have u57 : ¬ P 8408 := fun opp => cl16388 opp u56
  have u58 : P 3496 := Classical.byContradiction fun opp => cl25090 arg3 arg2 opp
  have u59 : ¬ P 8313 := fun opp => cl15737 opp u58
  have u60 : ¬ P 8314 := fun opp => cl15740 opp u59
  have u61 : ¬ P 3497 := fun opp => cl25021 opp arg3 arg2
  have u62 : ¬ P 8393 := fun opp => cl16281 opp u61
  have u63 : ¬ P 8406 := fun opp => cl16378 opp arg2
  have u64 : ¬ P 8251 := fun opp => cl15328 opp arg2
  have u65 : ¬ P 7993 := fun opp => cl26799 opp arg3
  have u66 : P 3528 := Classical.byContradiction fun opp => cl25168 arg3 opp
  have u67 : ¬ P 8320 := fun opp => cl15782 opp u66
  have u68 : ¬ P 8321 := fun opp => cl15785 opp u67
  have u69 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg3
  have u70 : ¬ P 7985 := fun opp => cl13502 opp u69
  have u71 : ¬ P 7986 := fun opp => cl13505 opp u70
  have u72 : P 2691 := Classical.byContradiction fun opp => cl26792 opp arg0 u63
  have u73 : ¬ P 8256 := fun opp => cl15360 opp u72
  have u74 : ¬ P 8257 := fun opp => cl15362 opp u73
  have u75 : P 2643 := Classical.byContradiction fun opp => cl26800 opp arg0 arg1 arg2 arg3
  have u76 : ¬ P 8411 := fun opp => cl16410 opp u75
  have u77 : ¬ P 2642 := fun opp => cl18704 u75 opp
  have u78 : ¬ P 8412 := fun opp => cl16412 opp u76
  have u79 : P 3097 := Classical.byContradiction fun opp => cl25194 u77 opp
  have u80 : P 8410 := Classical.byContradiction fun opp => cl16438 u0 u63 u57 opp u78 arg0
  have u81 : P 2569 := Classical.byContradiction fun opp => cl24913 u79 opp
  have u82 : P 2537 := Classical.byContradiction fun opp => cl25272 u79 opp
  have u83 : P 2505 := Classical.byContradiction fun opp => cl25391 u79 opp
  have u84 : P 8409 := Classical.byContradiction fun opp => cl16400 u80 opp
  have u85 : ¬ P 7990 := fun opp => cl13536 opp u81
  have u86 : ¬ P 7983 := fun opp => cl13491 opp u82
  have u87 : ¬ P 7976 := fun opp => cl13446 opp u83
  have u88 : ¬ P 2800 := fun opp => cl16397 u84 opp
  have u89 : ¬ P 2801 := fun opp => cl16398 u84 opp
  have u90 : ¬ P 7991 := fun opp => cl13538 opp u85
  have u91 : ¬ P 7984 := fun opp => cl13493 opp u86
  have u92 : ¬ P 7977 := fun opp => cl13448 opp u87
  have u93 : P 3280 := Classical.byContradiction fun opp => cl24856 u89 opp
  have u94 : P 7979 := Classical.byContradiction fun opp => cl13600 u15 u11 u8 u14 u13 u12 u9 u10 u7 u92 opp u6 u5 u91 u71 u4 u3 u90 u65 u2 u1
  have u95 : ¬ P 8420 := fun opp => cl16463 opp u93
  have u96 : P 7978 := Classical.byContradiction fun opp => cl13460 u94 opp
  have u97 : ¬ P 8421 := fun opp => cl16466 opp u95
  have u98 : ¬ P 2520 := fun opp => cl13457 u96 opp
  have u99 : ¬ P 2521 := fun opp => cl13458 u96 opp
  have u100 : P 3476 := Classical.byContradiction fun opp => cl24927 u98 arg3 opp
  have u101 : ¬ P 3561 := fun opp => cl18758 opp u98 arg3 arg2
  have u102 : ¬ P 8327 := fun opp => cl15827 opp u100
  have u103 : ¬ P 8386 := fun opp => cl16236 opp u101
  have u104 : ¬ P 8328 := fun opp => cl15830 opp u102
  have u105 : P 2500 := Classical.byContradiction fun opp => cl26802 opp arg0 arg1 arg2 arg3
  have u106 : ¬ P 8258 := fun opp => cl15371 opp u105
  have u107 : ¬ P 8259 := fun opp => cl15374 opp u106
  have u108 : ¬ P 2596 := fun opp => cl26773 u84 u107 u64 u74 opp
  have u109 : ¬ P 2974 := fun opp => cl18728 opp u108 u88
  have u110 : ¬ P 3409 := fun opp => cl25022 opp u108 arg3
  have u111 : P 3171 := Classical.byContradiction fun opp => cl25348 u108 u88 arg3 opp
  have u112 : ¬ P 8400 := fun opp => cl16327 opp u110
  have u113 : ¬ P 8422 := fun opp => cl16476 opp u111
  have u114 : ¬ P 8423 := fun opp => cl16478 opp u113
  have u115 : P 8417 := Classical.byContradiction fun opp => cl16504 u17 opp u55 u97 u114 u16
  have u116 : P 3371 := Classical.byContradiction fun opp => cl16444 u115 opp
  have u117 : P 3374 := Classical.byContradiction fun opp => cl16445 u115 opp
  have u118 : ¬ P 1644 := fun opp => cl18760 u117 opp u108 u88
  have u119 : P 1645 := Classical.byContradiction fun opp => cl18761 u117 opp u108 u88
  have u120 : P 3513 := Classical.byContradiction fun opp => cl26801 opp u112 u117 u116 u103 u99 u88 u62
  have u121 : ¬ P 1647 := fun opp => cl1795 u18 u118 opp
  have u122 : ¬ P 4176 := fun opp => cl1800 opp u119
  have u123 : ¬ P 8318 := fun opp => cl15771 opp u120
  have u124 : ¬ P 3512 := fun opp => cl18690 u120 opp
  have u125 : ¬ P 2010 := fun opp => cl10627 u19 opp u121
  have u126 : ¬ P 4177 := fun opp => cl1810 u20 u122 opp
  have u127 : ¬ P 8319 := fun opp => cl15773 opp u123
  have u128 : P 3481 := Classical.byContradiction fun opp => cl24864 opp u124
  have u129 : ¬ P 7121 := fun opp => cl10639 u21 opp u126
  have u130 : ¬ P 8311 := fun opp => cl15726 opp u128
  have u131 : P 2011 := Classical.byContradiction fun opp => cl10636 u129 u125 opp
  have u132 : ¬ P 8312 := fun opp => cl15728 opp u130
  have u133 : P 8326 := Classical.byContradiction fun opp => cl15880 u36 u35 u32 u33 u34 u31 u29 u28 u30 u132 u60 u27 u26 u127 u68 u25 u24 opp u104 u23 u22
  have u134 : P 8325 := Classical.byContradiction fun opp => cl15818 u133 opp
  have u135 : ¬ P 3461 := fun opp => cl15816 u134 opp
  have u136 : P 3552 := Classical.byContradiction fun opp => cl25631 u117 u116 u131 u98 u89 u109 arg3 u135 opp
  have u137 : P 3490 := Classical.byContradiction fun opp => cl25670 u117 u116 u131 u98 u89 u109 arg3 u135 opp
  have u138 : P 3396 := Classical.byContradiction fun opp => cl25700 u117 u116 u105 u131 u98 u89 u109 arg3 opp u135
  have u139 : ¬ P 8383 := fun opp => cl16217 opp u136
  have u140 : ¬ P 8390 := fun opp => cl16262 opp u137
  have u141 : ¬ P 8397 := fun opp => cl16307 opp u138
  have u142 : ¬ P 8384 := fun opp => cl16220 opp u139
  have u143 : ¬ P 8391 := fun opp => cl16265 opp u140
  have u144 : ¬ P 8398 := fun opp => cl16310 opp u141
  exact cl16372 u51 u50 u47 u46 u49 u48 u44 u43 u45 u142 u103 u42 u41 u143 u62 u40 u39 u144 u112 u38 u37

theorem rup26804 (P : Nat → Prop)
    (cl25047 : C25047 P)
    (cl25059 : C25059 P)
    (cl25372 : C25372 P)
    (cl25371 : C25371 P)
    (cl25183 : C25183 P)
    (cl25182 : C25182 P)
    (cl25526 : C25526 P)
    (cl25498 : C25498 P)
    (cl24923 : C24923 P)
    (cl25368 : C25368 P)
    (cl25364 : C25364 P)
    (cl25358 : C25358 P)
    (cl24878 : C24878 P)
    (cl25238 : C25238 P)
    (cl18683 : C18683 P)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl26799 : C26799 P)
    (cl25168 : C25168 P)
    (cl15782 : C15782 P)
    (cl15785 : C15785 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl24862 : C24862 P)
    (cl24895 : C24895 P)
    (cl24949 : C24949 P)
    (cl25020 : C25020 P)
    (cl25375 : C25375 P)
    (cl25629 : C25629 P)
    (cl15816 : C15816 P)
    (cl18707 : C18707 P)
    (cl15771 : C15771 P)
    (cl15726 : C15726 P)
    (cl25272 : C25272 P)
    (cl13446 : C13446 P)
    (cl15818 : C15818 P)
    (cl13544 : C13544 P)
    (cl15773 : C15773 P)
    (cl15728 : C15728 P)
    (cl13491 : C13491 P)
    (cl13448 : C13448 P)
    (cl15880 : C15880 P)
    (cl13493 : C13493 P)
    (cl15830 : C15830 P)
    (cl13600 : C13600 P)
    (cl15827 : C15827 P)
    (cl13460 : C13460 P)
    (cl24927 : C24927 P)
    (cl13457 : C13457 P)
    : C26804 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 8331 := fun opp => cl25047 opp
  have u1 : ¬ P 8330 := fun opp => cl25059 opp
  have u2 : ¬ P 8324 := fun opp => cl25372 opp
  have u3 : ¬ P 8323 := fun opp => cl25371 opp
  have u4 : ¬ P 8317 := fun opp => cl25183 opp
  have u5 : ¬ P 8316 := fun opp => cl25182 opp
  have u6 : ¬ P 8309 := fun opp => cl25526 opp
  have u7 : ¬ P 8307 := fun opp => cl25498 opp
  have u8 : ¬ P 8310 := fun opp => cl24923 opp
  have u9 : ¬ P 8305 := fun opp => cl25368 opp
  have u10 : ¬ P 8300 := fun opp => cl25364 opp
  have u11 : ¬ P 8302 := fun opp => cl25358 opp
  have u12 : ¬ P 8303 := fun opp => cl24878 opp
  have u13 : ¬ P 8298 := fun opp => cl25238 opp
  have u14 : P 8332 := Classical.byContradiction fun opp => cl18683 opp
  have u15 : ¬ P 7996 := fun opp => cl24997 opp
  have u16 : ¬ P 7995 := fun opp => cl24996 opp
  have u17 : ¬ P 7989 := fun opp => cl25083 opp
  have u18 : ¬ P 7988 := fun opp => cl25082 opp
  have u19 : ¬ P 7982 := fun opp => cl25005 opp
  have u20 : ¬ P 7981 := fun opp => cl25004 opp
  have u21 : ¬ P 7975 := fun opp => cl25728 opp
  have u22 : ¬ P 7965 := fun opp => cl25687 opp
  have u23 : ¬ P 7972 := fun opp => cl25685 opp
  have u24 : ¬ P 7974 := fun opp => cl25646 opp
  have u25 : ¬ P 7963 := fun opp => cl25652 opp
  have u26 : ¬ P 7970 := fun opp => cl25648 opp
  have u27 : ¬ P 7968 := fun opp => cl24971 opp
  have u28 : ¬ P 7967 := fun opp => cl25650 opp
  have u29 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u30 : ¬ P 7993 := fun opp => cl26799 opp arg2
  have u31 : P 3528 := Classical.byContradiction fun opp => cl25168 arg2 opp
  have u32 : ¬ P 8320 := fun opp => cl15782 opp u31
  have u33 : ¬ P 8321 := fun opp => cl15785 opp u32
  have u34 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg2
  have u35 : ¬ P 7985 := fun opp => cl13502 opp u34
  have u36 : ¬ P 7986 := fun opp => cl13505 opp u35
  have u37 : P 3461 := Classical.byContradiction fun opp => cl24862 arg0 opp
  have u38 : P 2581 := Classical.byContradiction fun opp => cl24895 arg0 opp
  have u39 : P 3513 := Classical.byContradiction fun opp => cl24949 arg0 opp
  have u40 : P 3481 := Classical.byContradiction fun opp => cl25020 arg0 opp
  have u41 : P 3097 := Classical.byContradiction fun opp => cl25375 arg0 opp
  have u42 : P 2505 := Classical.byContradiction fun opp => cl25629 arg0 opp
  have u43 : ¬ P 8325 := fun opp => cl15816 opp u37
  have u44 : ¬ P 2580 := fun opp => cl18707 u38 opp
  have u45 : ¬ P 8318 := fun opp => cl15771 opp u39
  have u46 : ¬ P 8311 := fun opp => cl15726 opp u40
  have u47 : P 2537 := Classical.byContradiction fun opp => cl25272 u41 opp
  have u48 : ¬ P 7976 := fun opp => cl13446 opp u42
  have u49 : ¬ P 8326 := fun opp => cl15818 opp u43
  have u50 : ¬ P 7991 := fun opp => cl13544 opp u44
  have u51 : ¬ P 8319 := fun opp => cl15773 opp u45
  have u52 : ¬ P 8312 := fun opp => cl15728 opp u46
  have u53 : ¬ P 7983 := fun opp => cl13491 opp u47
  have u54 : ¬ P 7977 := fun opp => cl13448 opp u48
  have u55 : P 8328 := Classical.byContradiction fun opp => cl15880 u14 u13 u10 u11 u12 u9 u7 u6 u8 u52 arg1 u5 u4 u51 u33 u3 u2 u49 opp u1 u0
  have u56 : ¬ P 7984 := fun opp => cl13493 opp u53
  have u57 : P 8327 := Classical.byContradiction fun opp => cl15830 u55 opp
  have u58 : P 7979 := Classical.byContradiction fun opp => cl13600 u29 u25 u22 u28 u27 u26 u23 u24 u21 u54 opp u20 u19 u56 u36 u18 u17 u50 u30 u16 u15
  have u59 : ¬ P 3476 := fun opp => cl15827 u57 opp
  have u60 : P 7978 := Classical.byContradiction fun opp => cl13460 u58 opp
  have u61 : P 2520 := Classical.byContradiction fun opp => cl24927 opp arg2 u59
  exact cl13457 u60 u61

theorem rup26805 (P : Nat → Prop)
    (cl23845 : C23845 P)
    (cl24691 : C24691 P)
    (cl23843 : C23843 P)
    (cl24689 : C24689 P)
    (cl18678 : C18678 P)
    (cl25212 : C25212 P)
    (cl24877 : C24877 P)
    (cl25331 : C25331 P)
    (cl25333 : C25333 P)
    (cl25541 : C25541 P)
    (cl25615 : C25615 P)
    (cl25614 : C25614 P)
    (cl25625 : C25625 P)
    (cl25306 : C25306 P)
    (cl25307 : C25307 P)
    (cl25425 : C25425 P)
    (cl25426 : C25426 P)
    (cl25174 : C25174 P)
    (cl25175 : C25175 P)
    (cl24370 : C24370 P)
    (cl24823 : C24823 P)
    (cl18683 : C18683 P)
    (cl25238 : C25238 P)
    (cl24878 : C24878 P)
    (cl25358 : C25358 P)
    (cl25364 : C25364 P)
    (cl25368 : C25368 P)
    (cl24923 : C24923 P)
    (cl25498 : C25498 P)
    (cl25526 : C25526 P)
    (cl25182 : C25182 P)
    (cl25183 : C25183 P)
    (cl25371 : C25371 P)
    (cl25372 : C25372 P)
    (cl18686 : C18686 P)
    (cl18687 : C18687 P)
    (cl26757 : C26757 P)
    (cl25059 : C25059 P)
    (cl25047 : C25047 P)
    (cl18681 : C18681 P)
    (cl18673 : C18673 P)
    (cl25650 : C25650 P)
    (cl24971 : C24971 P)
    (cl25648 : C25648 P)
    (cl25652 : C25652 P)
    (cl25646 : C25646 P)
    (cl25685 : C25685 P)
    (cl25687 : C25687 P)
    (cl25728 : C25728 P)
    (cl25004 : C25004 P)
    (cl25005 : C25005 P)
    (cl25082 : C25082 P)
    (cl25083 : C25083 P)
    (cl24996 : C24996 P)
    (cl24997 : C24997 P)
    (cl24113 : C24113 P)
    (cl23769 : C23769 P)
    (cl23847 : C23847 P)
    (cl23849 : C23849 P)
    (cl24490 : C24490 P)
    (cl24492 : C24492 P)
    (cl25090 : C25090 P)
    (cl15737 : C15737 P)
    (cl15740 : C15740 P)
    (cl26804 : C26804 P)
    (cl16421 : C16421 P)
    (cl16424 : C16424 P)
    (cl26803 : C26803 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl25577 : C25577 P)
    (cl25391 : C25391 P)
    (cl13446 : C13446 P)
    (cl13448 : C13448 P)
    (cl24913 : C24913 P)
    (cl13536 : C13536 P)
    (cl13538 : C13538 P)
    (cl26799 : C26799 P)
    (cl25272 : C25272 P)
    (cl13491 : C13491 P)
    (cl13493 : C13493 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13457 : C13457 P)
    (cl15328 : C15328 P)
    (cl16378 : C16378 P)
    (cl26792 : C26792 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl24941 : C24941 P)
    (cl15336 : C15336 P)
    (cl15338 : C15338 P)
    (cl24920 : C24920 P)
    (cl24888 : C24888 P)
    (cl15348 : C15348 P)
    (cl15350 : C15350 P)
    (cl15388 : C15388 P)
    (cl15374 : C15374 P)
    (cl15371 : C15371 P)
    (cl25168 : C25168 P)
    (cl15782 : C15782 P)
    (cl15785 : C15785 P)
    (cl25021 : C25021 P)
    (cl16281 : C16281 P)
    (cl13458 : C13458 P)
    (cl18758 : C18758 P)
    (cl16236 : C16236 P)
    (cl25011 : C25011 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24954 : C24954 P)
    (cl24991 : C24991 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl26794 : C26794 P)
    (cl13796 : C13796 P)
    (cl13793 : C13793 P)
    (cl25022 : C25022 P)
    (cl16327 : C16327 P)
    (cl25403 : C25403 P)
    (cl16476 : C16476 P)
    (cl16478 : C16478 P)
    (cl24982 : C24982 P)
    (cl16464 : C16464 P)
    (cl16466 : C16466 P)
    (cl24846 : C24846 P)
    (cl25347 : C25347 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl24874 : C24874 P)
    (cl16398 : C16398 P)
    (cl16400 : C16400 P)
    (cl16438 : C16438 P)
    (cl16388 : C16388 P)
    (cl16386 : C16386 P)
    (cl24859 : C24859 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16504 : C16504 P)
    (cl16445 : C16445 P)
    (cl26801 : C26801 P)
    (cl15771 : C15771 P)
    (cl15773 : C15773 P)
    (cl24927 : C24927 P)
    (cl15827 : C15827 P)
    (cl15830 : C15830 P)
    (cl18690 : C18690 P)
    (cl24864 : C24864 P)
    (cl15726 : C15726 P)
    (cl15728 : C15728 P)
    (cl15880 : C15880 P)
    (cl15818 : C15818 P)
    (cl15816 : C15816 P)
    (cl25453 : C25453 P)
    (cl6652 : C6652 P)
    (cl4411 : C4411 P)
    (cl24980 : C24980 P)
    (cl14732 : C14732 P)
    (cl14735 : C14735 P)
    (cl24865 : C24865 P)
    (cl14766 : C14766 P)
    (cl14768 : C14768 P)
    (cl24843 : C24843 P)
    (cl25091 : C25091 P)
    (cl14676 : C14676 P)
    (cl14678 : C14678 P)
    (cl24939 : C24939 P)
    (cl14721 : C14721 P)
    (cl14723 : C14723 P)
    (cl24885 : C24885 P)
    (cl14778 : C14778 P)
    (cl14780 : C14780 P)
    (cl14830 : C14830 P)
    (cl14690 : C14690 P)
    (cl14687 : C14687 P)
    (cl18718 : C18718 P)
    (cl25308 : C25308 P)
    (cl8500 : C8500 P)
    (cl12640 : C12640 P)
    (cl18714 : C18714 P)
    (cl4900 : C4900 P)
    (cl10753 : C10753 P)
    (cl18717 : C18717 P)
    (cl4905 : C4905 P)
    (cl4915 : C4915 P)
    (cl10765 : C10765 P)
    (cl10762 : C10762 P)
    (cl16310 : C16310 P)
    (cl16316 : C16316 P)
    (cl16307 : C16307 P)
    (cl25664 : C25664 P)
    (cl25636 : C25636 P)
    (cl25634 : C25634 P)
    (cl4929 : C4929 P)
    (cl4924 : C4924 P)
    (cl4939 : C4939 P)
    (cl9550 : C9550 P)
    (cl9562 : C9562 P)
    (cl9559 : C9559 P)
    : C26805 P := by
  intro arg0 arg1 arg2
  have u0 : P 5214 := Classical.byContradiction fun opp => cl23845 opp
  have u1 : P 7164 := Classical.byContradiction fun opp => cl24691 opp
  have u2 : P 5209 := Classical.byContradiction fun opp => cl23843 opp
  have u3 : P 7160 := Classical.byContradiction fun opp => cl24689 opp
  have u4 : P 8177 := Classical.byContradiction fun opp => cl18678 opp
  have u5 : ¬ P 8143 := fun opp => cl25212 opp
  have u6 : ¬ P 8148 := fun opp => cl24877 opp
  have u7 : ¬ P 8147 := fun opp => cl25331 opp
  have u8 : ¬ P 8145 := fun opp => cl25333 opp
  have u9 : ¬ P 8150 := fun opp => cl25541 opp
  have u10 : ¬ P 8155 := fun opp => cl25615 opp
  have u11 : ¬ P 8154 := fun opp => cl25614 opp
  have u12 : ¬ P 8152 := fun opp => cl25625 opp
  have u13 : ¬ P 8161 := fun opp => cl25306 opp
  have u14 : ¬ P 8162 := fun opp => cl25307 opp
  have u15 : ¬ P 8168 := fun opp => cl25425 opp
  have u16 : ¬ P 8169 := fun opp => cl25426 opp
  have u17 : ¬ P 8175 := fun opp => cl25174 opp
  have u18 : ¬ P 8176 := fun opp => cl25175 opp
  have u19 : P 6409 := Classical.byContradiction fun opp => cl24370 opp
  have u20 : P 7789 := Classical.byContradiction fun opp => cl24823 opp
  have u21 : P 8332 := Classical.byContradiction fun opp => cl18683 opp
  have u22 : ¬ P 8298 := fun opp => cl25238 opp
  have u23 : ¬ P 8303 := fun opp => cl24878 opp
  have u24 : ¬ P 8302 := fun opp => cl25358 opp
  have u25 : ¬ P 8300 := fun opp => cl25364 opp
  have u26 : ¬ P 8305 := fun opp => cl25368 opp
  have u27 : ¬ P 8310 := fun opp => cl24923 opp
  have u28 : ¬ P 8307 := fun opp => cl25498 opp
  have u29 : ¬ P 8309 := fun opp => cl25526 opp
  have u30 : ¬ P 8316 := fun opp => cl25182 opp
  have u31 : ¬ P 8317 := fun opp => cl25183 opp
  have u32 : ¬ P 8323 := fun opp => cl25371 opp
  have u33 : ¬ P 8324 := fun opp => cl25372 opp
  have u34 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u35 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u36 : ¬ P 8425 := fun opp => cl26757 opp
  have u37 : ¬ P 8330 := fun opp => cl25059 opp
  have u38 : ¬ P 8331 := fun opp => cl25047 opp
  have u39 : P 8260 := Classical.byContradiction fun opp => cl18681 opp
  have u40 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u41 : ¬ P 7967 := fun opp => cl25650 opp
  have u42 : ¬ P 7968 := fun opp => cl24971 opp
  have u43 : ¬ P 7970 := fun opp => cl25648 opp
  have u44 : ¬ P 7963 := fun opp => cl25652 opp
  have u45 : ¬ P 7974 := fun opp => cl25646 opp
  have u46 : ¬ P 7972 := fun opp => cl25685 opp
  have u47 : ¬ P 7965 := fun opp => cl25687 opp
  have u48 : ¬ P 7975 := fun opp => cl25728 opp
  have u49 : ¬ P 7981 := fun opp => cl25004 opp
  have u50 : ¬ P 7982 := fun opp => cl25005 opp
  have u51 : ¬ P 7988 := fun opp => cl25082 opp
  have u52 : ¬ P 7989 := fun opp => cl25083 opp
  have u53 : ¬ P 7995 := fun opp => cl24996 opp
  have u54 : ¬ P 7996 := fun opp => cl24997 opp
  have u55 : P 5793 := Classical.byContradiction fun opp => cl24113 opp
  have u56 : P 5046 := Classical.byContradiction fun opp => cl23769 opp
  have u57 : P 5217 := Classical.byContradiction fun opp => cl23847 opp
  have u58 : P 5222 := Classical.byContradiction fun opp => cl23849 opp
  have u59 : P 6759 := Classical.byContradiction fun opp => cl24490 opp
  have u60 : P 6763 := Classical.byContradiction fun opp => cl24492 opp
  have u61 : P 3496 := Classical.byContradiction fun opp => cl25090 arg2 arg1 opp
  have u62 : ¬ P 8313 := fun opp => cl15737 opp u61
  have u63 : ¬ P 8314 := fun opp => cl15740 opp u62
  have u64 : P 2452 := Classical.byContradiction fun opp => cl26804 opp u63 arg2
  have u65 : ¬ P 8413 := fun opp => cl16421 opp u64
  have u66 : ¬ P 8414 := fun opp => cl16424 opp u65
  have u67 : ¬ P 2926 := fun opp => cl26803 u66 opp arg1 arg2
  have u68 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg2
  have u69 : ¬ P 7985 := fun opp => cl13502 opp u68
  have u70 : ¬ P 7986 := fun opp => cl13505 opp u69
  have u71 : P 3097 := Classical.byContradiction fun opp => cl25577 u67 arg2 opp
  have u72 : P 2505 := Classical.byContradiction fun opp => cl25391 u71 opp
  have u73 : ¬ P 7976 := fun opp => cl13446 opp u72
  have u74 : ¬ P 7977 := fun opp => cl13448 opp u73
  have u75 : P 2569 := Classical.byContradiction fun opp => cl24913 u71 opp
  have u76 : ¬ P 7990 := fun opp => cl13536 opp u75
  have u77 : ¬ P 7991 := fun opp => cl13538 opp u76
  have u78 : ¬ P 7993 := fun opp => cl26799 opp arg2
  have u79 : P 2537 := Classical.byContradiction fun opp => cl25272 u71 opp
  have u80 : ¬ P 7983 := fun opp => cl13491 opp u79
  have u81 : ¬ P 7984 := fun opp => cl13493 opp u80
  have u82 : P 7979 := Classical.byContradiction fun opp => cl13600 u40 u44 u47 u41 u42 u43 u46 u45 u48 u74 opp u49 u50 u81 u70 u51 u52 u77 u78 u53 u54
  have u83 : P 7978 := Classical.byContradiction fun opp => cl13460 u82 opp
  have u84 : ¬ P 2520 := fun opp => cl13457 u83 opp
  have u85 : ¬ P 8251 := fun opp => cl15328 opp arg1
  have u86 : ¬ P 8406 := fun opp => cl16378 opp arg1
  have u87 : P 2691 := Classical.byContradiction fun opp => cl26792 opp u66 u86
  have u88 : ¬ P 8256 := fun opp => cl15360 opp u87
  have u89 : ¬ P 8257 := fun opp => cl15362 opp u88
  have u90 : P 2975 := Classical.byContradiction fun opp => cl24941 u67 opp
  have u91 : ¬ P 8252 := fun opp => cl15336 opp u90
  have u92 : ¬ P 8253 := fun opp => cl15338 opp u91
  have u93 : ¬ P 2800 := fun opp => cl24920 opp u67
  have u94 : P 2849 := Classical.byContradiction fun opp => cl24888 u93 opp
  have u95 : ¬ P 8254 := fun opp => cl15348 opp u94
  have u96 : ¬ P 8255 := fun opp => cl15350 opp u95
  have u97 : P 8259 := Classical.byContradiction fun opp => cl15388 u39 u85 u92 u96 u89 opp
  have u98 : P 8258 := Classical.byContradiction fun opp => cl15374 u97 opp
  have u99 : ¬ P 2500 := fun opp => cl15371 u98 opp
  have u100 : P 3528 := Classical.byContradiction fun opp => cl25168 arg2 opp
  have u101 : ¬ P 8320 := fun opp => cl15782 opp u100
  have u102 : ¬ P 8321 := fun opp => cl15785 opp u101
  have u103 : ¬ P 3497 := fun opp => cl25021 opp arg2 arg1
  have u104 : ¬ P 8393 := fun opp => cl16281 opp u103
  have u105 : ¬ P 2521 := fun opp => cl13458 u83 opp
  have u106 : ¬ P 3561 := fun opp => cl18758 opp u84 arg2 arg1
  have u107 : ¬ P 8386 := fun opp => cl16236 opp u106
  have u108 : P 3371 := Classical.byContradiction fun opp => cl25011 u67 opp
  have u109 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg2
  have u110 : ¬ P 8021 := fun opp => cl13748 opp u109
  have u111 : ¬ P 8022 := fun opp => cl13751 opp u110
  have u112 : ¬ P 3370 := fun opp => cl24954 opp u67
  have u113 : P 2712 := Classical.byContradiction fun opp => cl24991 opp arg2 u112
  have u114 : ¬ P 8014 := fun opp => cl13703 opp u113
  have u115 : ¬ P 8015 := fun opp => cl13706 opp u114
  have u116 : P 8029 := Classical.byContradiction fun opp => cl26794 u99 u115 opp u111
  have u117 : P 8028 := Classical.byContradiction fun opp => cl13796 u116 opp
  have u118 : ¬ P 2596 := fun opp => cl13793 u117 opp
  have u119 : ¬ P 3409 := fun opp => cl25022 opp u118 arg2
  have u120 : ¬ P 8400 := fun opp => cl16327 opp u119
  have u121 : P 3171 := Classical.byContradiction fun opp => cl25403 u67 arg2 opp
  have u122 : ¬ P 8422 := fun opp => cl16476 opp u121
  have u123 : ¬ P 8423 := fun opp => cl16478 opp u122
  have u124 : P 3281 := Classical.byContradiction fun opp => cl24982 u84 u67 arg2 opp
  have u125 : ¬ P 8420 := fun opp => cl16464 opp u124
  have u126 : ¬ P 8421 := fun opp => cl16466 opp u125
  have u127 : ¬ P 2974 := fun opp => cl24846 opp u67
  have u128 : P 2643 := Classical.byContradiction fun opp => cl25347 opp u127 arg2
  have u129 : ¬ P 8411 := fun opp => cl16410 opp u128
  have u130 : ¬ P 8412 := fun opp => cl16412 opp u129
  have u131 : P 2801 := Classical.byContradiction fun opp => cl24874 u124 opp
  have u132 : ¬ P 8409 := fun opp => cl16398 opp u131
  have u133 : ¬ P 8410 := fun opp => cl16400 opp u132
  have u134 : P 8408 := Classical.byContradiction fun opp => cl16438 u34 u86 opp u133 u130 u66
  have u135 : P 8407 := Classical.byContradiction fun opp => cl16388 u134 opp
  have u136 : ¬ P 2927 := fun opp => cl16386 u135 opp
  have u137 : P 3358 := Classical.byContradiction fun opp => cl24859 u136 opp
  have u138 : ¬ P 8418 := fun opp => cl16451 opp u137
  have u139 : ¬ P 8419 := fun opp => cl16454 opp u138
  have u140 : P 8417 := Classical.byContradiction fun opp => cl16504 u35 opp u139 u126 u123 u36
  have u141 : P 3374 := Classical.byContradiction fun opp => cl16445 u140 opp
  have u142 : P 3513 := Classical.byContradiction fun opp => cl26801 opp u120 u141 u108 u107 u105 u93 u104
  have u143 : ¬ P 8318 := fun opp => cl15771 opp u142
  have u144 : ¬ P 8319 := fun opp => cl15773 opp u143
  have u145 : P 3476 := Classical.byContradiction fun opp => cl24927 u84 arg2 opp
  have u146 : ¬ P 8327 := fun opp => cl15827 opp u145
  have u147 : ¬ P 8328 := fun opp => cl15830 opp u146
  have u148 : ¬ P 3512 := fun opp => cl18690 u142 opp
  have u149 : P 3481 := Classical.byContradiction fun opp => cl24864 opp u148
  have u150 : ¬ P 8311 := fun opp => cl15726 opp u149
  have u151 : ¬ P 8312 := fun opp => cl15728 opp u150
  have u152 : P 8326 := Classical.byContradiction fun opp => cl15880 u21 u22 u25 u24 u23 u26 u28 u29 u27 u151 u63 u30 u31 u144 u102 u32 u33 opp u147 u37 u38
  have u153 : P 8325 := Classical.byContradiction fun opp => cl15818 u152 opp
  have u154 : ¬ P 3461 := fun opp => cl15816 u153 opp
  have u155 : P 1820 := Classical.byContradiction fun opp => cl25453 opp u99 u84 u67 arg2 u154
  have u156 : P 1739 := Classical.byContradiction fun opp => cl6652 u55 u155 opp
  have u157 : P 1736 := Classical.byContradiction fun opp => cl4411 u56 opp u156
  have u158 : P 3224 := Classical.byContradiction fun opp => cl24980 arg2 opp
  have u159 : ¬ P 8165 := fun opp => cl14732 opp u158
  have u160 : ¬ P 8166 := fun opp => cl14735 opp u159
  have u161 : P 3109 := Classical.byContradiction fun opp => cl24865 u99 opp
  have u162 : ¬ P 8170 := fun opp => cl14766 opp u161
  have u163 : ¬ P 8171 := fun opp => cl14768 opp u162
  have u164 : ¬ P 3108 := fun opp => cl24843 opp u99
  have u165 : P 3177 := Classical.byContradiction fun opp => cl25091 u164 opp
  have u166 : ¬ P 8156 := fun opp => cl14676 opp u165
  have u167 : ¬ P 8157 := fun opp => cl14678 opp u166
  have u168 : P 3209 := Classical.byContradiction fun opp => cl24939 u164 opp
  have u169 : ¬ P 8163 := fun opp => cl14721 opp u168
  have u170 : ¬ P 8164 := fun opp => cl14723 opp u169
  have u171 : P 3125 := Classical.byContradiction fun opp => cl24885 u118 opp
  have u172 : ¬ P 8172 := fun opp => cl14778 opp u171
  have u173 : ¬ P 8173 := fun opp => cl14780 opp u172
  have u174 : P 8159 := Classical.byContradiction fun opp => cl14830 u4 u5 u8 u7 u6 u9 u12 u11 u10 u167 opp u13 u14 u170 u160 u15 u16 u163 u173 u17 u18
  have u175 : P 8158 := Classical.byContradiction fun opp => cl14690 u174 opp
  have u176 : ¬ P 3192 := fun opp => cl14687 u175 opp
  have u177 : ¬ P 3373 := fun opp => cl18718 opp arg2 u176
  have u178 : P 1916 := Classical.byContradiction fun opp => cl25308 opp u99 u67 u177 u154
  have u179 : P 1919 := Classical.byContradiction fun opp => cl8500 u19 u178 opp
  have u180 : P 2048 := Classical.byContradiction fun opp => cl12640 u20 opp u179
  have u181 : ¬ P 1762 := fun opp => cl18714 u141 opp u67
  have u182 : ¬ P 1765 := fun opp => cl4900 u2 u181 opp
  have u183 : ¬ P 2012 := fun opp => cl10753 u3 opp u182
  have u184 : P 1763 := Classical.byContradiction fun opp => cl18717 u141 opp u67
  have u185 : ¬ P 5211 := fun opp => cl4905 opp u184
  have u186 : ¬ P 5212 := fun opp => cl4915 u0 u185 opp
  have u187 : ¬ P 7163 := fun opp => cl10765 u1 opp u186
  have u188 : P 2013 := Classical.byContradiction fun opp => cl10762 u187 u183 opp
  have u189 : P 8397 := Classical.byContradiction fun opp => cl16310 arg0 opp
  have u190 : P 3395 := Classical.byContradiction fun opp => cl16316 arg0 opp
  have u191 : ¬ P 3396 := fun opp => cl16307 u189 opp
  have u192 : ¬ P 1957 := fun opp => cl25664 u190 u141 u180 u188 opp u157 u84 u118 u67 arg2 u154
  have u193 : P 1767 := Classical.byContradiction fun opp => cl25636 u141 u188 u157 opp u99 u84 u118 u67 arg2 u191 u154
  have u194 : ¬ P 1766 := fun opp => cl25634 u141 u188 opp u157 u99 u84 u118 u67 arg2 u191 u154
  have u195 : ¬ P 5219 := fun opp => cl4929 opp u193
  have u196 : ¬ P 1769 := fun opp => cl4924 u57 u194 opp
  have u197 : ¬ P 5220 := fun opp => cl4939 u58 u195 opp
  have u198 : ¬ P 1956 := fun opp => cl9550 u59 opp u196
  have u199 : ¬ P 6762 := fun opp => cl9562 u60 opp u197
  exact cl9559 u199 u198 u192

theorem rup26806 (P : Nat → Prop)
    (cl18681 : C18681 P)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl18686 : C18686 P)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl23843 : C23843 P)
    (cl24689 : C24689 P)
    (cl23845 : C23845 P)
    (cl24691 : C24691 P)
    (cl25047 : C25047 P)
    (cl25059 : C25059 P)
    (cl25372 : C25372 P)
    (cl25371 : C25371 P)
    (cl25183 : C25183 P)
    (cl25182 : C25182 P)
    (cl25526 : C25526 P)
    (cl25498 : C25498 P)
    (cl24923 : C24923 P)
    (cl25368 : C25368 P)
    (cl25364 : C25364 P)
    (cl25358 : C25358 P)
    (cl24878 : C24878 P)
    (cl25238 : C25238 P)
    (cl18683 : C18683 P)
    (cl24113 : C24113 P)
    (cl23769 : C23769 P)
    (cl25043 : C25043 P)
    (cl25117 : C25117 P)
    (cl25149 : C25149 P)
    (cl25346 : C25346 P)
    (cl25039 : C25039 P)
    (cl25055 : C25055 P)
    (cl25409 : C25409 P)
    (cl25232 : C25232 P)
    (cl25036 : C25036 P)
    (cl25226 : C25226 P)
    (cl25121 : C25121 P)
    (cl24945 : C24945 P)
    (cl24958 : C24958 P)
    (cl24900 : C24900 P)
    (cl18685 : C18685 P)
    (cl26799 : C26799 P)
    (cl25168 : C25168 P)
    (cl15782 : C15782 P)
    (cl15785 : C15785 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl15328 : C15328 P)
    (cl16378 : C16378 P)
    (cl25021 : C25021 P)
    (cl25090 : C25090 P)
    (cl16281 : C16281 P)
    (cl15737 : C15737 P)
    (cl15740 : C15740 P)
    (cl26804 : C26804 P)
    (cl16421 : C16421 P)
    (cl16424 : C16424 P)
    (cl26792 : C26792 P)
    (cl26803 : C26803 P)
    (cl15360 : C15360 P)
    (cl24846 : C24846 P)
    (cl24920 : C24920 P)
    (cl24941 : C24941 P)
    (cl24954 : C24954 P)
    (cl25011 : C25011 P)
    (cl25403 : C25403 P)
    (cl25577 : C25577 P)
    (cl15362 : C15362 P)
    (cl25347 : C25347 P)
    (cl24888 : C24888 P)
    (cl15336 : C15336 P)
    (cl24991 : C24991 P)
    (cl16476 : C16476 P)
    (cl24913 : C24913 P)
    (cl25272 : C25272 P)
    (cl25391 : C25391 P)
    (cl16410 : C16410 P)
    (cl15348 : C15348 P)
    (cl15338 : C15338 P)
    (cl13703 : C13703 P)
    (cl16478 : C16478 P)
    (cl13536 : C13536 P)
    (cl13491 : C13491 P)
    (cl13446 : C13446 P)
    (cl16412 : C16412 P)
    (cl15350 : C15350 P)
    (cl13706 : C13706 P)
    (cl13538 : C13538 P)
    (cl13493 : C13493 P)
    (cl13448 : C13448 P)
    (cl15388 : C15388 P)
    (cl13600 : C13600 P)
    (cl15374 : C15374 P)
    (cl13460 : C13460 P)
    (cl15371 : C15371 P)
    (cl13457 : C13457 P)
    (cl13458 : C13458 P)
    (cl26794 : C26794 P)
    (cl24927 : C24927 P)
    (cl18758 : C18758 P)
    (cl24982 : C24982 P)
    (cl13796 : C13796 P)
    (cl15827 : C15827 P)
    (cl16236 : C16236 P)
    (cl16464 : C16464 P)
    (cl24874 : C24874 P)
    (cl13793 : C13793 P)
    (cl15830 : C15830 P)
    (cl16466 : C16466 P)
    (cl16398 : C16398 P)
    (cl25022 : C25022 P)
    (cl16400 : C16400 P)
    (cl16327 : C16327 P)
    (cl16438 : C16438 P)
    (cl16388 : C16388 P)
    (cl16386 : C16386 P)
    (cl24859 : C24859 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16504 : C16504 P)
    (cl16445 : C16445 P)
    (cl18714 : C18714 P)
    (cl18717 : C18717 P)
    (cl26801 : C26801 P)
    (cl4900 : C4900 P)
    (cl4905 : C4905 P)
    (cl15771 : C15771 P)
    (cl18690 : C18690 P)
    (cl10753 : C10753 P)
    (cl4915 : C4915 P)
    (cl15773 : C15773 P)
    (cl24864 : C24864 P)
    (cl10765 : C10765 P)
    (cl15726 : C15726 P)
    (cl10762 : C10762 P)
    (cl15728 : C15728 P)
    (cl15880 : C15880 P)
    (cl15818 : C15818 P)
    (cl15816 : C15816 P)
    (cl25453 : C25453 P)
    (cl6652 : C6652 P)
    (cl4411 : C4411 P)
    (cl25594 : C25594 P)
    (cl16217 : C16217 P)
    (cl16220 : C16220 P)
    (cl26805 : C26805 P)
    (cl16372 : C16372 P)
    (cl16265 : C16265 P)
    (cl16270 : C16270 P)
    (cl16262 : C16262 P)
    (cl25630 : C25630 P)
    : C26806 P := by
  intro arg0 arg1
  have u0 : P 8260 := Classical.byContradiction fun opp => cl18681 opp
  have u1 : ¬ P 7996 := fun opp => cl24997 opp
  have u2 : ¬ P 7995 := fun opp => cl24996 opp
  have u3 : ¬ P 7989 := fun opp => cl25083 opp
  have u4 : ¬ P 7988 := fun opp => cl25082 opp
  have u5 : ¬ P 7982 := fun opp => cl25005 opp
  have u6 : ¬ P 7981 := fun opp => cl25004 opp
  have u7 : ¬ P 7975 := fun opp => cl25728 opp
  have u8 : ¬ P 7965 := fun opp => cl25687 opp
  have u9 : ¬ P 7972 := fun opp => cl25685 opp
  have u10 : ¬ P 7974 := fun opp => cl25646 opp
  have u11 : ¬ P 7963 := fun opp => cl25652 opp
  have u12 : ¬ P 7970 := fun opp => cl25648 opp
  have u13 : ¬ P 7968 := fun opp => cl24971 opp
  have u14 : ¬ P 7967 := fun opp => cl25650 opp
  have u15 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u16 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u17 : ¬ P 8425 := fun opp => cl26757 opp
  have u18 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u19 : P 5209 := Classical.byContradiction fun opp => cl23843 opp
  have u20 : P 7160 := Classical.byContradiction fun opp => cl24689 opp
  have u21 : P 5214 := Classical.byContradiction fun opp => cl23845 opp
  have u22 : P 7164 := Classical.byContradiction fun opp => cl24691 opp
  have u23 : ¬ P 8331 := fun opp => cl25047 opp
  have u24 : ¬ P 8330 := fun opp => cl25059 opp
  have u25 : ¬ P 8324 := fun opp => cl25372 opp
  have u26 : ¬ P 8323 := fun opp => cl25371 opp
  have u27 : ¬ P 8317 := fun opp => cl25183 opp
  have u28 : ¬ P 8316 := fun opp => cl25182 opp
  have u29 : ¬ P 8309 := fun opp => cl25526 opp
  have u30 : ¬ P 8307 := fun opp => cl25498 opp
  have u31 : ¬ P 8310 := fun opp => cl24923 opp
  have u32 : ¬ P 8305 := fun opp => cl25368 opp
  have u33 : ¬ P 8300 := fun opp => cl25364 opp
  have u34 : ¬ P 8302 := fun opp => cl25358 opp
  have u35 : ¬ P 8303 := fun opp => cl24878 opp
  have u36 : ¬ P 8298 := fun opp => cl25238 opp
  have u37 : P 8332 := Classical.byContradiction fun opp => cl18683 opp
  have u38 : P 5793 := Classical.byContradiction fun opp => cl24113 opp
  have u39 : P 5046 := Classical.byContradiction fun opp => cl23769 opp
  have u40 : ¬ P 8403 := fun opp => cl25043 opp
  have u41 : ¬ P 8402 := fun opp => cl25117 opp
  have u42 : ¬ P 8396 := fun opp => cl25149 opp
  have u43 : ¬ P 8395 := fun opp => cl25346 opp
  have u44 : ¬ P 8389 := fun opp => cl25039 opp
  have u45 : ¬ P 8388 := fun opp => cl25055 opp
  have u46 : ¬ P 8381 := fun opp => cl25409 opp
  have u47 : ¬ P 8379 := fun opp => cl25232 opp
  have u48 : ¬ P 8382 := fun opp => cl25036 opp
  have u49 : ¬ P 8374 := fun opp => cl25226 opp
  have u50 : ¬ P 8372 := fun opp => cl25121 opp
  have u51 : ¬ P 8377 := fun opp => cl24945 opp
  have u52 : ¬ P 8375 := fun opp => cl24958 opp
  have u53 : ¬ P 8370 := fun opp => cl24900 opp
  have u54 : P 8404 := Classical.byContradiction fun opp => cl18685 opp
  have u55 : ¬ P 7993 := fun opp => cl26799 opp arg1
  have u56 : P 3528 := Classical.byContradiction fun opp => cl25168 arg1 opp
  have u57 : ¬ P 8320 := fun opp => cl15782 opp u56
  have u58 : ¬ P 8321 := fun opp => cl15785 opp u57
  have u59 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg1
  have u60 : ¬ P 8021 := fun opp => cl13748 opp u59
  have u61 : ¬ P 8022 := fun opp => cl13751 opp u60
  have u62 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg1
  have u63 : ¬ P 7985 := fun opp => cl13502 opp u62
  have u64 : ¬ P 7986 := fun opp => cl13505 opp u63
  have u65 : ¬ P 8251 := fun opp => cl15328 opp arg0
  have u66 : ¬ P 8406 := fun opp => cl16378 opp arg0
  have u67 : ¬ P 3497 := fun opp => cl25021 opp arg1 arg0
  have u68 : P 3496 := Classical.byContradiction fun opp => cl25090 arg1 arg0 opp
  have u69 : ¬ P 8393 := fun opp => cl16281 opp u67
  have u70 : ¬ P 8313 := fun opp => cl15737 opp u68
  have u71 : ¬ P 8314 := fun opp => cl15740 opp u70
  have u72 : P 2452 := Classical.byContradiction fun opp => cl26804 opp u71 arg1
  have u73 : ¬ P 8413 := fun opp => cl16421 opp u72
  have u74 : ¬ P 8414 := fun opp => cl16424 opp u73
  have u75 : P 2691 := Classical.byContradiction fun opp => cl26792 opp u74 u66
  have u76 : ¬ P 2926 := fun opp => cl26803 u74 opp arg0 arg1
  have u77 : ¬ P 8256 := fun opp => cl15360 opp u75
  have u78 : ¬ P 2974 := fun opp => cl24846 opp u76
  have u79 : ¬ P 2800 := fun opp => cl24920 opp u76
  have u80 : P 2975 := Classical.byContradiction fun opp => cl24941 u76 opp
  have u81 : ¬ P 3370 := fun opp => cl24954 opp u76
  have u82 : P 3371 := Classical.byContradiction fun opp => cl25011 u76 opp
  have u83 : P 3171 := Classical.byContradiction fun opp => cl25403 u76 arg1 opp
  have u84 : P 3097 := Classical.byContradiction fun opp => cl25577 u76 arg1 opp
  have u85 : ¬ P 8257 := fun opp => cl15362 opp u77
  have u86 : P 2643 := Classical.byContradiction fun opp => cl25347 opp u78 arg1
  have u87 : P 2849 := Classical.byContradiction fun opp => cl24888 u79 opp
  have u88 : ¬ P 8252 := fun opp => cl15336 opp u80
  have u89 : P 2712 := Classical.byContradiction fun opp => cl24991 opp arg1 u81
  have u90 : ¬ P 8422 := fun opp => cl16476 opp u83
  have u91 : P 2569 := Classical.byContradiction fun opp => cl24913 u84 opp
  have u92 : P 2537 := Classical.byContradiction fun opp => cl25272 u84 opp
  have u93 : P 2505 := Classical.byContradiction fun opp => cl25391 u84 opp
  have u94 : ¬ P 8411 := fun opp => cl16410 opp u86
  have u95 : ¬ P 8254 := fun opp => cl15348 opp u87
  have u96 : ¬ P 8253 := fun opp => cl15338 opp u88
  have u97 : ¬ P 8014 := fun opp => cl13703 opp u89
  have u98 : ¬ P 8423 := fun opp => cl16478 opp u90
  have u99 : ¬ P 7990 := fun opp => cl13536 opp u91
  have u100 : ¬ P 7983 := fun opp => cl13491 opp u92
  have u101 : ¬ P 7976 := fun opp => cl13446 opp u93
  have u102 : ¬ P 8412 := fun opp => cl16412 opp u94
  have u103 : ¬ P 8255 := fun opp => cl15350 opp u95
  have u104 : ¬ P 8015 := fun opp => cl13706 opp u97
  have u105 : ¬ P 7991 := fun opp => cl13538 opp u99
  have u106 : ¬ P 7984 := fun opp => cl13493 opp u100
  have u107 : ¬ P 7977 := fun opp => cl13448 opp u101
  have u108 : P 8259 := Classical.byContradiction fun opp => cl15388 u0 u65 u96 u103 u85 opp
  have u109 : P 7979 := Classical.byContradiction fun opp => cl13600 u15 u11 u8 u14 u13 u12 u9 u10 u7 u107 opp u6 u5 u106 u64 u4 u3 u105 u55 u2 u1
  have u110 : P 8258 := Classical.byContradiction fun opp => cl15374 u108 opp
  have u111 : P 7978 := Classical.byContradiction fun opp => cl13460 u109 opp
  have u112 : ¬ P 2500 := fun opp => cl15371 u110 opp
  have u113 : ¬ P 2520 := fun opp => cl13457 u111 opp
  have u114 : ¬ P 2521 := fun opp => cl13458 u111 opp
  have u115 : P 8029 := Classical.byContradiction fun opp => cl26794 u112 u104 opp u61
  have u116 : P 3476 := Classical.byContradiction fun opp => cl24927 u113 arg1 opp
  have u117 : ¬ P 3561 := fun opp => cl18758 opp u113 arg1 arg0
  have u118 : P 3281 := Classical.byContradiction fun opp => cl24982 u113 u76 arg1 opp
  have u119 : P 8028 := Classical.byContradiction fun opp => cl13796 u115 opp
  have u120 : ¬ P 8327 := fun opp => cl15827 opp u116
  have u121 : ¬ P 8386 := fun opp => cl16236 opp u117
  have u122 : ¬ P 8420 := fun opp => cl16464 opp u118
  have u123 : P 2801 := Classical.byContradiction fun opp => cl24874 u118 opp
  have u124 : ¬ P 2596 := fun opp => cl13793 u119 opp
  have u125 : ¬ P 8328 := fun opp => cl15830 opp u120
  have u126 : ¬ P 8421 := fun opp => cl16466 opp u122
  have u127 : ¬ P 8409 := fun opp => cl16398 opp u123
  have u128 : ¬ P 3409 := fun opp => cl25022 opp u124 arg1
  have u129 : ¬ P 8410 := fun opp => cl16400 opp u127
  have u130 : ¬ P 8400 := fun opp => cl16327 opp u128
  have u131 : P 8408 := Classical.byContradiction fun opp => cl16438 u16 u66 opp u129 u102 u74
  have u132 : P 8407 := Classical.byContradiction fun opp => cl16388 u131 opp
  have u133 : ¬ P 2927 := fun opp => cl16386 u132 opp
  have u134 : P 3358 := Classical.byContradiction fun opp => cl24859 u133 opp
  have u135 : ¬ P 8418 := fun opp => cl16451 opp u134
  have u136 : ¬ P 8419 := fun opp => cl16454 opp u135
  have u137 : P 8417 := Classical.byContradiction fun opp => cl16504 u18 opp u136 u126 u98 u17
  have u138 : P 3374 := Classical.byContradiction fun opp => cl16445 u137 opp
  have u139 : ¬ P 1762 := fun opp => cl18714 u138 opp u76
  have u140 : P 1763 := Classical.byContradiction fun opp => cl18717 u138 opp u76
  have u141 : P 3513 := Classical.byContradiction fun opp => cl26801 opp u130 u138 u82 u121 u114 u79 u69
  have u142 : ¬ P 1765 := fun opp => cl4900 u19 u139 opp
  have u143 : ¬ P 5211 := fun opp => cl4905 opp u140
  have u144 : ¬ P 8318 := fun opp => cl15771 opp u141
  have u145 : ¬ P 3512 := fun opp => cl18690 u141 opp
  have u146 : ¬ P 2012 := fun opp => cl10753 u20 opp u142
  have u147 : ¬ P 5212 := fun opp => cl4915 u21 u143 opp
  have u148 : ¬ P 8319 := fun opp => cl15773 opp u144
  have u149 : P 3481 := Classical.byContradiction fun opp => cl24864 opp u145
  have u150 : ¬ P 7163 := fun opp => cl10765 u22 opp u147
  have u151 : ¬ P 8311 := fun opp => cl15726 opp u149
  have u152 : P 2013 := Classical.byContradiction fun opp => cl10762 u150 u146 opp
  have u153 : ¬ P 8312 := fun opp => cl15728 opp u151
  have u154 : P 8326 := Classical.byContradiction fun opp => cl15880 u37 u36 u33 u34 u35 u32 u30 u29 u31 u153 u71 u28 u27 u148 u58 u26 u25 opp u125 u24 u23
  have u155 : P 8325 := Classical.byContradiction fun opp => cl15818 u154 opp
  have u156 : ¬ P 3461 := fun opp => cl15816 u155 opp
  have u157 : P 1820 := Classical.byContradiction fun opp => cl25453 opp u112 u113 u76 arg1 u156
  have u158 : P 1739 := Classical.byContradiction fun opp => cl6652 u38 u157 opp
  have u159 : P 1736 := Classical.byContradiction fun opp => cl4411 u39 opp u158
  have u160 : P 3552 := Classical.byContradiction fun opp => cl25594 u138 u152 u159 u112 u113 u124 u76 arg1 u156 opp
  have u161 : ¬ P 8383 := fun opp => cl16217 opp u160
  have u162 : ¬ P 8384 := fun opp => cl16220 opp u161
  have u163 : ¬ P 8398 := fun opp => cl26805 opp arg0 arg1
  have u164 : P 8391 := Classical.byContradiction fun opp => cl16372 u54 u53 u50 u49 u52 u51 u47 u46 u48 u162 u121 u45 u44 opp u69 u43 u42 u163 u130 u41 u40
  have u165 : P 8390 := Classical.byContradiction fun opp => cl16265 u164 opp
  have u166 : P 3489 := Classical.byContradiction fun opp => cl16270 u164 opp
  have u167 : ¬ P 3490 := fun opp => cl16262 u165 opp
  exact cl25630 u166 u138 u152 u159 u113 u124 u76 arg1 u156 u167

theorem rup26807 (P : Nat → Prop)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl26806 : C26806 P)
    (cl25138 : C25138 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16439 : C16439 P)
    (cl16442 : C16442 P)
    (cl25403 : C25403 P)
    (cl24982 : C24982 P)
    (cl16476 : C16476 P)
    (cl16464 : C16464 P)
    (cl16478 : C16478 P)
    (cl16466 : C16466 P)
    (cl16504 : C16504 P)
    : C26807 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 8425 := fun opp => cl26757 opp
  have u1 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u2 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg2
  have u3 : P 3358 := Classical.byContradiction fun opp => cl25138 u2 opp
  have u4 : ¬ P 8418 := fun opp => cl16451 opp u3
  have u5 : ¬ P 8419 := fun opp => cl16454 opp u4
  have u6 : ¬ P 8416 := fun opp => cl16439 opp u2
  have u7 : ¬ P 8417 := fun opp => cl16442 opp u6
  have u8 : P 3171 := Classical.byContradiction fun opp => cl25403 arg0 arg2 opp
  have u9 : P 3281 := Classical.byContradiction fun opp => cl24982 arg1 arg0 arg2 opp
  have u10 : ¬ P 8422 := fun opp => cl16476 opp u8
  have u11 : ¬ P 8420 := fun opp => cl16464 opp u9
  have u12 : ¬ P 8423 := fun opp => cl16478 opp u10
  have u13 : ¬ P 8421 := fun opp => cl16466 opp u11
  exact cl16504 u1 u7 u5 u13 u12 u0

theorem rup26808 (P : Nat → Prop)
    (cl25175 : C25175 P)
    (cl25174 : C25174 P)
    (cl25426 : C25426 P)
    (cl25425 : C25425 P)
    (cl25307 : C25307 P)
    (cl25306 : C25306 P)
    (cl25625 : C25625 P)
    (cl25614 : C25614 P)
    (cl25615 : C25615 P)
    (cl25541 : C25541 P)
    (cl25333 : C25333 P)
    (cl25331 : C25331 P)
    (cl24877 : C24877 P)
    (cl25212 : C25212 P)
    (cl18678 : C18678 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24980 : C24980 P)
    (cl14732 : C14732 P)
    (cl14735 : C14735 P)
    (cl24843 : C24843 P)
    (cl24865 : C24865 P)
    (cl26794 : C26794 P)
    (cl24939 : C24939 P)
    (cl25091 : C25091 P)
    (cl14766 : C14766 P)
    (cl13796 : C13796 P)
    (cl14721 : C14721 P)
    (cl14676 : C14676 P)
    (cl14768 : C14768 P)
    (cl13793 : C13793 P)
    (cl14723 : C14723 P)
    (cl14678 : C14678 P)
    (cl24885 : C24885 P)
    (cl14830 : C14830 P)
    (cl14778 : C14778 P)
    (cl14780 : C14780 P)
    : C26808 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8176 := fun opp => cl25175 opp
  have u1 : ¬ P 8175 := fun opp => cl25174 opp
  have u2 : ¬ P 8169 := fun opp => cl25426 opp
  have u3 : ¬ P 8168 := fun opp => cl25425 opp
  have u4 : ¬ P 8162 := fun opp => cl25307 opp
  have u5 : ¬ P 8161 := fun opp => cl25306 opp
  have u6 : ¬ P 8152 := fun opp => cl25625 opp
  have u7 : ¬ P 8154 := fun opp => cl25614 opp
  have u8 : ¬ P 8155 := fun opp => cl25615 opp
  have u9 : ¬ P 8150 := fun opp => cl25541 opp
  have u10 : ¬ P 8145 := fun opp => cl25333 opp
  have u11 : ¬ P 8147 := fun opp => cl25331 opp
  have u12 : ¬ P 8148 := fun opp => cl24877 opp
  have u13 : ¬ P 8143 := fun opp => cl25212 opp
  have u14 : P 8177 := Classical.byContradiction fun opp => cl18678 opp
  have u15 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg3
  have u16 : ¬ P 8021 := fun opp => cl13748 opp u15
  have u17 : ¬ P 8022 := fun opp => cl13751 opp u16
  have u18 : P 3224 := Classical.byContradiction fun opp => cl24980 arg3 opp
  have u19 : ¬ P 8165 := fun opp => cl14732 opp u18
  have u20 : ¬ P 8166 := fun opp => cl14735 opp u19
  have u21 : ¬ P 3108 := fun opp => cl24843 opp arg0
  have u22 : P 3109 := Classical.byContradiction fun opp => cl24865 arg0 opp
  have u23 : P 8029 := Classical.byContradiction fun opp => cl26794 arg0 arg2 opp u17
  have u24 : P 3209 := Classical.byContradiction fun opp => cl24939 u21 opp
  have u25 : P 3177 := Classical.byContradiction fun opp => cl25091 u21 opp
  have u26 : ¬ P 8170 := fun opp => cl14766 opp u22
  have u27 : P 8028 := Classical.byContradiction fun opp => cl13796 u23 opp
  have u28 : ¬ P 8163 := fun opp => cl14721 opp u24
  have u29 : ¬ P 8156 := fun opp => cl14676 opp u25
  have u30 : ¬ P 8171 := fun opp => cl14768 opp u26
  have u31 : ¬ P 2596 := fun opp => cl13793 u27 opp
  have u32 : ¬ P 8164 := fun opp => cl14723 opp u28
  have u33 : ¬ P 8157 := fun opp => cl14678 opp u29
  have u34 : P 3125 := Classical.byContradiction fun opp => cl24885 u31 opp
  have u35 : P 8173 := Classical.byContradiction fun opp => cl14830 u14 u13 u10 u11 u12 u9 u6 u7 u8 u33 arg1 u5 u4 u32 u20 u3 u2 u30 opp u1 u0
  have u36 : ¬ P 8172 := fun opp => cl14778 opp u34
  exact cl14780 u35 u36

theorem rup26809 (P : Nat → Prop)
    (cl25283 : C25283 P)
    (cl25412 : C25412 P)
    (cl25398 : C25398 P)
    (cl25522 : C25522 P)
    (cl25252 : C25252 P)
    (cl25251 : C25251 P)
    (cl25619 : C25619 P)
    (cl25618 : C25618 P)
    (cl25581 : C25581 P)
    (cl25329 : C25329 P)
    (cl25311 : C25311 P)
    (cl25271 : C25271 P)
    (cl24909 : C24909 P)
    (cl24912 : C24912 P)
    (cl18679 : C18679 P)
    (cl24959 : C24959 P)
    (cl14986 : C14986 P)
    (cl15031 : C15031 P)
    (cl24875 : C24875 P)
    (cl25295 : C25295 P)
    (cl14974 : C14974 P)
    (cl14921 : C14921 P)
    (cl15076 : C15076 P)
    (cl14924 : C14924 P)
    : C26809 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 8212 := fun opp => cl25283 opp
  have u1 : ¬ P 8211 := fun opp => cl25412 opp
  have u2 : ¬ P 8205 := fun opp => cl25398 opp
  have u3 : ¬ P 8204 := fun opp => cl25522 opp
  have u4 : ¬ P 8198 := fun opp => cl25252 opp
  have u5 : ¬ P 8197 := fun opp => cl25251 opp
  have u6 : ¬ P 8191 := fun opp => cl25619 opp
  have u7 : ¬ P 8190 := fun opp => cl25618 opp
  have u8 : ¬ P 8188 := fun opp => cl25581 opp
  have u9 : ¬ P 8183 := fun opp => cl25329 opp
  have u10 : ¬ P 8186 := fun opp => cl25311 opp
  have u11 : ¬ P 8181 := fun opp => cl25271 opp
  have u12 : ¬ P 8184 := fun opp => cl24909 opp
  have u13 : ¬ P 8179 := fun opp => cl24912 opp
  have u14 : P 8213 := Classical.byContradiction fun opp => cl18679 opp
  have u15 : ¬ P 3225 := fun opp => cl24959 opp arg4
  have u16 : ¬ P 8202 := fun opp => cl14986 opp u15
  have u17 : ¬ P 8209 := fun opp => cl15031 opp arg4
  have u18 : ¬ P 3209 := fun opp => cl24875 opp arg0
  have u19 : P 3288 := Classical.byContradiction fun opp => cl25295 arg3 arg0 opp
  have u20 : ¬ P 8200 := fun opp => cl14974 opp u18
  have u21 : ¬ P 8192 := fun opp => cl14921 opp u19
  have u22 : P 8193 := Classical.byContradiction fun opp => cl15076 u14 u13 u11 u9 u12 u10 u8 u7 u6 opp arg2 u5 u4 u20 u16 u3 u2 arg1 u17 u1 u0
  exact cl14924 u22 u21

theorem rup26810 (P : Nat → Prop)
    (cl18686 : C18686 P)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl25248 : C25248 P)
    (cl25247 : C25247 P)
    (cl25303 : C25303 P)
    (cl25302 : C25302 P)
    (cl25256 : C25256 P)
    (cl25255 : C25255 P)
    (cl25690 : C25690 P)
    (cl25659 : C25659 P)
    (cl25656 : C25656 P)
    (cl25655 : C25655 P)
    (cl25447 : C25447 P)
    (cl25395 : C25395 P)
    (cl24916 : C24916 P)
    (cl25393 : C25393 P)
    (cl18677 : C18677 P)
    (cl18681 : C18681 P)
    (cl23359 : C23359 P)
    (cl24681 : C24681 P)
    (cl23361 : C23361 P)
    (cl24683 : C24683 P)
    (cl24976 : C24976 P)
    (cl25051 : C25051 P)
    (cl25041 : C25041 P)
    (cl25223 : C25223 P)
    (cl24974 : C24974 P)
    (cl24986 : C24986 P)
    (cl25643 : C25643 P)
    (cl25514 : C25514 P)
    (cl25489 : C25489 P)
    (cl25451 : C25451 P)
    (cl25449 : C25449 P)
    (cl25214 : C25214 P)
    (cl25035 : C25035 P)
    (cl25216 : C25216 P)
    (cl18676 : C18676 P)
    (cl25175 : C25175 P)
    (cl25174 : C25174 P)
    (cl25426 : C25426 P)
    (cl25425 : C25425 P)
    (cl25307 : C25307 P)
    (cl25306 : C25306 P)
    (cl25625 : C25625 P)
    (cl25614 : C25614 P)
    (cl25615 : C25615 P)
    (cl25541 : C25541 P)
    (cl25333 : C25333 P)
    (cl25331 : C25331 P)
    (cl24877 : C24877 P)
    (cl25212 : C25212 P)
    (cl18678 : C18678 P)
    (cl25283 : C25283 P)
    (cl25412 : C25412 P)
    (cl25398 : C25398 P)
    (cl25522 : C25522 P)
    (cl25252 : C25252 P)
    (cl25251 : C25251 P)
    (cl25619 : C25619 P)
    (cl25618 : C25618 P)
    (cl25581 : C25581 P)
    (cl25329 : C25329 P)
    (cl25311 : C25311 P)
    (cl25271 : C25271 P)
    (cl24909 : C24909 P)
    (cl24912 : C24912 P)
    (cl18679 : C18679 P)
    (cl25153 : C25153 P)
    (cl25351 : C25351 P)
    (cl25338 : C25338 P)
    (cl25494 : C25494 P)
    (cl25067 : C25067 P)
    (cl25066 : C25066 P)
    (cl25529 : C25529 P)
    (cl25458 : C25458 P)
    (cl24964 : C24964 P)
    (cl25361 : C25361 P)
    (cl25289 : C25289 P)
    (cl25017 : C25017 P)
    (cl24910 : C24910 P)
    (cl24948 : C24948 P)
    (cl18684 : C18684 P)
    (cl26807 : C26807 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl24935 : C24935 P)
    (cl14442 : C14442 P)
    (cl14444 : C14444 P)
    (cl26806 : C26806 P)
    (cl26779 : C26779 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl26799 : C26799 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24980 : C24980 P)
    (cl14732 : C14732 P)
    (cl14735 : C14735 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl24860 : C24860 P)
    (cl18695 : C18695 P)
    (cl16081 : C16081 P)
    (cl25134 : C25134 P)
    (cl16036 : C16036 P)
    (cl24959 : C24959 P)
    (cl14986 : C14986 P)
    (cl15031 : C15031 P)
    (cl24856 : C24856 P)
    (cl24857 : C24857 P)
    (cl24881 : C24881 P)
    (cl25160 : C25160 P)
    (cl16398 : C16398 P)
    (cl15348 : C15348 P)
    (cl25421 : C25421 P)
    (cl25465 : C25465 P)
    (cl25500 : C25500 P)
    (cl16410 : C16410 P)
    (cl16400 : C16400 P)
    (cl15350 : C15350 P)
    (cl14520 : C14520 P)
    (cl24913 : C24913 P)
    (cl25272 : C25272 P)
    (cl25391 : C25391 P)
    (cl14475 : C14475 P)
    (cl14430 : C14430 P)
    (cl16412 : C16412 P)
    (cl14522 : C14522 P)
    (cl13536 : C13536 P)
    (cl13491 : C13491 P)
    (cl13446 : C13446 P)
    (cl14477 : C14477 P)
    (cl14432 : C14432 P)
    (cl16438 : C16438 P)
    (cl13538 : C13538 P)
    (cl13493 : C13493 P)
    (cl13448 : C13448 P)
    (cl16376 : C16376 P)
    (cl16377 : C16377 P)
    (cl13600 : C13600 P)
    (cl16373 : C16373 P)
    (cl16374 : C16374 P)
    (cl13460 : C13460 P)
    (cl15327 : C15327 P)
    (cl24965 : C24965 P)
    (cl24991 : C24991 P)
    (cl13458 : C13458 P)
    (cl14247 : C14247 P)
    (cl13703 : C13703 P)
    (cl14292 : C14292 P)
    (cl26797 : C26797 P)
    (cl13706 : C13706 P)
    (cl24925 : C24925 P)
    (cl14532 : C14532 P)
    (cl18719 : C18719 P)
    (cl14534 : C14534 P)
    (cl14934 : C14934 P)
    (cl14584 : C14584 P)
    (cl14936 : C14936 P)
    (cl14489 : C14489 P)
    (cl14486 : C14486 P)
    (cl18720 : C18720 P)
    (cl18762 : C18762 P)
    (cl14688 : C14688 P)
    (cl15984 : C15984 P)
    (cl14690 : C14690 P)
    (cl15986 : C15986 P)
    (cl26808 : C26808 P)
    (cl15371 : C15371 P)
    (cl15374 : C15374 P)
    (cl15388 : C15388 P)
    (cl15338 : C15338 P)
    (cl15335 : C15335 P)
    (cl15336 : C15336 P)
    (cl18715 : C18715 P)
    (cl18716 : C18716 P)
    (cl24896 : C24896 P)
    (cl1795 : C1795 P)
    (cl1800 : C1800 P)
    (cl13793 : C13793 P)
    (cl10627 : C10627 P)
    (cl1810 : C1810 P)
    (cl13796 : C13796 P)
    (cl10639 : C10639 P)
    (cl26771 : C26771 P)
    (cl10636 : C10636 P)
    (cl25201 : C25201 P)
    (cl25582 : C25582 P)
    (cl25672 : C25672 P)
    (cl25740 : C25740 P)
    (cl25475 : C25475 P)
    (cl25552 : C25552 P)
    (cl14765 : C14765 P)
    (cl15011 : C15011 P)
    (cl16061 : C16061 P)
    (cl14273 : C14273 P)
    (cl14183 : C14183 P)
    (cl14228 : C14228 P)
    (cl14768 : C14768 P)
    (cl15014 : C15014 P)
    (cl16064 : C16064 P)
    (cl14276 : C14276 P)
    (cl14186 : C14186 P)
    (cl14231 : C14231 P)
    (cl14338 : C14338 P)
    (cl14198 : C14198 P)
    (cl14195 : C14195 P)
    (cl24870 : C24870 P)
    (cl14778 : C14778 P)
    (cl14780 : C14780 P)
    (cl26809 : C26809 P)
    (cl14676 : C14676 P)
    (cl14678 : C14678 P)
    (cl14830 : C14830 P)
    (cl14723 : C14723 P)
    (cl14721 : C14721 P)
    (cl14974 : C14974 P)
    (cl25420 : C25420 P)
    (cl15076 : C15076 P)
    (cl16016 : C16016 P)
    (cl14924 : C14924 P)
    (cl16019 : C16019 P)
    (cl14922 : C14922 P)
    (cl16126 : C16126 P)
    (cl25079 : C25079 P)
    (cl15974 : C15974 P)
    (cl15971 : C15971 P)
    : C26810 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u1 : ¬ P 7996 := fun opp => cl24997 opp
  have u2 : ¬ P 7995 := fun opp => cl24996 opp
  have u3 : ¬ P 7989 := fun opp => cl25083 opp
  have u4 : ¬ P 7988 := fun opp => cl25082 opp
  have u5 : ¬ P 7982 := fun opp => cl25005 opp
  have u6 : ¬ P 7981 := fun opp => cl25004 opp
  have u7 : ¬ P 7975 := fun opp => cl25728 opp
  have u8 : ¬ P 7965 := fun opp => cl25687 opp
  have u9 : ¬ P 7972 := fun opp => cl25685 opp
  have u10 : ¬ P 7974 := fun opp => cl25646 opp
  have u11 : ¬ P 7963 := fun opp => cl25652 opp
  have u12 : ¬ P 7970 := fun opp => cl25648 opp
  have u13 : ¬ P 7968 := fun opp => cl24971 opp
  have u14 : ¬ P 7967 := fun opp => cl25650 opp
  have u15 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u16 : ¬ P 8140 := fun opp => cl25248 opp
  have u17 : ¬ P 8139 := fun opp => cl25247 opp
  have u18 : ¬ P 8133 := fun opp => cl25303 opp
  have u19 : ¬ P 8132 := fun opp => cl25302 opp
  have u20 : ¬ P 8126 := fun opp => cl25256 opp
  have u21 : ¬ P 8125 := fun opp => cl25255 opp
  have u22 : ¬ P 8116 := fun opp => cl25690 opp
  have u23 : ¬ P 8114 := fun opp => cl25659 opp
  have u24 : ¬ P 8119 := fun opp => cl25656 opp
  have u25 : ¬ P 8118 := fun opp => cl25655 opp
  have u26 : ¬ P 8109 := fun opp => cl25447 opp
  have u27 : ¬ P 8107 := fun opp => cl25395 opp
  have u28 : ¬ P 8112 := fun opp => cl24916 opp
  have u29 : ¬ P 8111 := fun opp => cl25393 opp
  have u30 : P 8141 := Classical.byContradiction fun opp => cl18677 opp
  have u31 : P 8260 := Classical.byContradiction fun opp => cl18681 opp
  have u32 : P 4174 := Classical.byContradiction fun opp => cl23359 opp
  have u33 : P 7118 := Classical.byContradiction fun opp => cl24681 opp
  have u34 : P 4179 := Classical.byContradiction fun opp => cl23361 opp
  have u35 : P 7122 := Classical.byContradiction fun opp => cl24683 opp
  have u36 : ¬ P 8104 := fun opp => cl24976 opp
  have u37 : ¬ P 8103 := fun opp => cl25051 opp
  have u38 : ¬ P 8097 := fun opp => cl25041 opp
  have u39 : ¬ P 8096 := fun opp => cl25223 opp
  have u40 : ¬ P 8090 := fun opp => cl24974 opp
  have u41 : ¬ P 8089 := fun opp => cl24986 opp
  have u42 : ¬ P 8083 := fun opp => cl25643 opp
  have u43 : ¬ P 8082 := fun opp => cl25514 opp
  have u44 : ¬ P 8075 := fun opp => cl25489 opp
  have u45 : ¬ P 8073 := fun opp => cl25451 opp
  have u46 : ¬ P 8080 := fun opp => cl25449 opp
  have u47 : ¬ P 8078 := fun opp => cl25214 opp
  have u48 : ¬ P 8076 := fun opp => cl25035 opp
  have u49 : ¬ P 8071 := fun opp => cl25216 opp
  have u50 : P 8105 := Classical.byContradiction fun opp => cl18676 opp
  have u51 : ¬ P 8176 := fun opp => cl25175 opp
  have u52 : ¬ P 8175 := fun opp => cl25174 opp
  have u53 : ¬ P 8169 := fun opp => cl25426 opp
  have u54 : ¬ P 8168 := fun opp => cl25425 opp
  have u55 : ¬ P 8162 := fun opp => cl25307 opp
  have u56 : ¬ P 8161 := fun opp => cl25306 opp
  have u57 : ¬ P 8152 := fun opp => cl25625 opp
  have u58 : ¬ P 8154 := fun opp => cl25614 opp
  have u59 : ¬ P 8155 := fun opp => cl25615 opp
  have u60 : ¬ P 8150 := fun opp => cl25541 opp
  have u61 : ¬ P 8145 := fun opp => cl25333 opp
  have u62 : ¬ P 8147 := fun opp => cl25331 opp
  have u63 : ¬ P 8148 := fun opp => cl24877 opp
  have u64 : ¬ P 8143 := fun opp => cl25212 opp
  have u65 : P 8177 := Classical.byContradiction fun opp => cl18678 opp
  have u66 : ¬ P 8212 := fun opp => cl25283 opp
  have u67 : ¬ P 8211 := fun opp => cl25412 opp
  have u68 : ¬ P 8205 := fun opp => cl25398 opp
  have u69 : ¬ P 8204 := fun opp => cl25522 opp
  have u70 : ¬ P 8198 := fun opp => cl25252 opp
  have u71 : ¬ P 8197 := fun opp => cl25251 opp
  have u72 : ¬ P 8191 := fun opp => cl25619 opp
  have u73 : ¬ P 8190 := fun opp => cl25618 opp
  have u74 : ¬ P 8188 := fun opp => cl25581 opp
  have u75 : ¬ P 8183 := fun opp => cl25329 opp
  have u76 : ¬ P 8186 := fun opp => cl25311 opp
  have u77 : ¬ P 8181 := fun opp => cl25271 opp
  have u78 : ¬ P 8184 := fun opp => cl24909 opp
  have u79 : ¬ P 8179 := fun opp => cl24912 opp
  have u80 : P 8213 := Classical.byContradiction fun opp => cl18679 opp
  have u81 : ¬ P 8367 := fun opp => cl25153 opp
  have u82 : ¬ P 8366 := fun opp => cl25351 opp
  have u83 : ¬ P 8360 := fun opp => cl25338 opp
  have u84 : ¬ P 8359 := fun opp => cl25494 opp
  have u85 : ¬ P 8353 := fun opp => cl25067 opp
  have u86 : ¬ P 8352 := fun opp => cl25066 opp
  have u87 : ¬ P 8345 := fun opp => cl25529 opp
  have u88 : ¬ P 8343 := fun opp => cl25458 opp
  have u89 : ¬ P 8346 := fun opp => cl24964 opp
  have u90 : ¬ P 8338 := fun opp => cl25361 opp
  have u91 : ¬ P 8336 := fun opp => cl25289 opp
  have u92 : ¬ P 8341 := fun opp => cl25017 opp
  have u93 : ¬ P 8339 := fun opp => cl24910 opp
  have u94 : ¬ P 8334 := fun opp => cl24948 opp
  have u95 : P 8368 := Classical.byContradiction fun opp => cl18684 opp
  have u96 : P 2926 := Classical.byContradiction fun opp => cl26807 opp arg2 arg4
  have u97 : ¬ P 8407 := fun opp => cl16385 opp u96
  have u98 : ¬ P 8408 := fun opp => cl16388 opp u97
  have u99 : P 3049 := Classical.byContradiction fun opp => cl24935 arg2 opp
  have u100 : ¬ P 8122 := fun opp => cl14442 opp u99
  have u101 : ¬ P 8123 := fun opp => cl14444 opp u100
  have u102 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg4
  have u103 : P 2691 := Classical.byContradiction fun opp => cl26779 opp u102
  have u104 : ¬ P 8256 := fun opp => cl15360 opp u103
  have u105 : ¬ P 8257 := fun opp => cl15362 opp u104
  have u106 : ¬ P 7993 := fun opp => cl26799 opp arg4
  have u107 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg4
  have u108 : ¬ P 8021 := fun opp => cl13748 opp u107
  have u109 : ¬ P 8022 := fun opp => cl13751 opp u108
  have u110 : P 3224 := Classical.byContradiction fun opp => cl24980 arg4 opp
  have u111 : ¬ P 8165 := fun opp => cl14732 opp u110
  have u112 : ¬ P 8166 := fun opp => cl14735 opp u111
  have u113 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg4
  have u114 : ¬ P 7985 := fun opp => cl13502 opp u113
  have u115 : ¬ P 7986 := fun opp => cl13505 opp u114
  have u116 : P 3432 := Classical.byContradiction fun opp => cl24860 arg4 opp
  have u117 : ¬ P 3433 := fun opp => cl18695 opp u116
  have u118 : ¬ P 8364 := fun opp => cl16081 opp u117
  have u119 : ¬ P 3529 := fun opp => cl25134 opp arg4
  have u120 : ¬ P 8357 := fun opp => cl16036 opp u119
  have u121 : ¬ P 3225 := fun opp => cl24959 opp arg4
  have u122 : ¬ P 8202 := fun opp => cl14986 opp u121
  have u123 : ¬ P 8209 := fun opp => cl15031 opp arg4
  have u124 : P 2801 := Classical.byContradiction fun opp => cl24856 opp arg0
  have u125 : P 2849 := Classical.byContradiction fun opp => cl24857 opp arg0
  have u126 : ¬ P 2800 := fun opp => cl24881 opp arg0
  have u127 : P 2643 := Classical.byContradiction fun opp => cl25160 opp arg0
  have u128 : ¬ P 8409 := fun opp => cl16398 opp u124
  have u129 : ¬ P 8254 := fun opp => cl15348 opp u125
  have u130 : P 3097 := Classical.byContradiction fun opp => cl25421 u126 opp
  have u131 : P 3065 := Classical.byContradiction fun opp => cl25465 u126 opp
  have u132 : P 3033 := Classical.byContradiction fun opp => cl25500 u126 opp
  have u133 : ¬ P 8411 := fun opp => cl16410 opp u127
  have u134 : ¬ P 8410 := fun opp => cl16400 opp u128
  have u135 : ¬ P 8255 := fun opp => cl15350 opp u129
  have u136 : ¬ P 8134 := fun opp => cl14520 opp u130
  have u137 : P 2569 := Classical.byContradiction fun opp => cl24913 u130 opp
  have u138 : P 2537 := Classical.byContradiction fun opp => cl25272 u130 opp
  have u139 : P 2505 := Classical.byContradiction fun opp => cl25391 u130 opp
  have u140 : ¬ P 8127 := fun opp => cl14475 opp u131
  have u141 : ¬ P 8120 := fun opp => cl14430 opp u132
  have u142 : ¬ P 8412 := fun opp => cl16412 opp u133
  have u143 : ¬ P 8135 := fun opp => cl14522 opp u136
  have u144 : ¬ P 7990 := fun opp => cl13536 opp u137
  have u145 : ¬ P 7983 := fun opp => cl13491 opp u138
  have u146 : ¬ P 7976 := fun opp => cl13446 opp u139
  have u147 : ¬ P 8128 := fun opp => cl14477 opp u140
  have u148 : ¬ P 8121 := fun opp => cl14432 opp u141
  have u149 : P 8406 := Classical.byContradiction fun opp => cl16438 u0 opp u98 u134 u142 arg3
  have u150 : ¬ P 7991 := fun opp => cl13538 opp u144
  have u151 : ¬ P 7984 := fun opp => cl13493 opp u145
  have u152 : ¬ P 7977 := fun opp => cl13448 opp u146
  have u153 : P 8405 := Classical.byContradiction fun opp => cl16376 u149 opp
  have u154 : P 3369 := Classical.byContradiction fun opp => cl16377 u149 opp
  have u155 : P 7979 := Classical.byContradiction fun opp => cl13600 u15 u11 u8 u14 u13 u12 u9 u10 u7 u152 opp u6 u5 u151 u115 u4 u3 u150 u106 u2 u1
  have u156 : ¬ P 3370 := fun opp => cl16373 u153 opp
  have u157 : ¬ P 3371 := fun opp => cl16374 u153 opp
  have u158 : P 7978 := Classical.byContradiction fun opp => cl13460 u155 opp
  have u159 : ¬ P 8251 := fun opp => cl15327 opp u156
  have u160 : ¬ P 2713 := fun opp => cl24965 opp arg4 u156
  have u161 : P 2712 := Classical.byContradiction fun opp => cl24991 opp arg4 u156
  have u162 : ¬ P 2521 := fun opp => cl13458 u158 opp
  have u163 : ¬ P 8094 := fun opp => cl14247 opp u160
  have u164 : ¬ P 8014 := fun opp => cl13703 opp u161
  have u165 : ¬ P 8101 := fun opp => cl14292 opp u162
  have u166 : P 2585 := Classical.byContradiction fun opp => cl26797 u149 u127 u102 u162 opp u109
  have u167 : ¬ P 8015 := fun opp => cl13706 opp u164
  have u168 : P 3113 := Classical.byContradiction fun opp => cl24925 u166 opp
  have u169 : ¬ P 8136 := fun opp => cl14532 opp u168
  have u170 : P 3305 := Classical.byContradiction fun opp => cl18719 u102 u168 opp
  have u171 : ¬ P 8137 := fun opp => cl14534 opp u169
  have u172 : ¬ P 8194 := fun opp => cl14934 opp u170
  have u173 : P 8130 := Classical.byContradiction fun opp => cl14584 u30 u27 u26 u29 u28 u23 u22 u25 u24 u148 u101 u21 u20 u147 opp u19 u18 u143 u171 u17 u16
  have u174 : ¬ P 8195 := fun opp => cl14936 opp u172
  have u175 : P 8129 := Classical.byContradiction fun opp => cl14489 u173 opp
  have u176 : ¬ P 3080 := fun opp => cl14486 u175 opp
  have u177 : P 3193 := Classical.byContradiction fun opp => cl18720 u102 u176 opp
  have u178 : P 3561 := Classical.byContradiction fun opp => cl18762 u102 u162 u176 opp
  have u179 : ¬ P 8158 := fun opp => cl14688 opp u177
  have u180 : ¬ P 8349 := fun opp => cl15984 opp u178
  have u181 : ¬ P 8159 := fun opp => cl14690 opp u179
  have u182 : ¬ P 8350 := fun opp => cl15986 opp u180
  have u183 : P 2500 := Classical.byContradiction fun opp => cl26808 opp u181 u167 arg4
  have u184 : ¬ P 8258 := fun opp => cl15371 opp u183
  have u185 : ¬ P 8259 := fun opp => cl15374 opp u184
  have u186 : P 8253 := Classical.byContradiction fun opp => cl15388 u31 u159 opp u135 u105 u185
  have u187 : P 8252 := Classical.byContradiction fun opp => cl15338 u186 opp
  have u188 : ¬ P 2974 := fun opp => cl15335 u187 opp
  have u189 : ¬ P 2975 := fun opp => cl15336 u187 opp
  have u190 : ¬ P 1644 := fun opp => cl18715 arg1 opp u188
  have u191 : P 1645 := Classical.byContradiction fun opp => cl18716 arg1 opp u188
  have u192 : P 2596 := Classical.byContradiction fun opp => cl24896 opp u189 arg0
  have u193 : ¬ P 1647 := fun opp => cl1795 u32 u190 opp
  have u194 : ¬ P 4176 := fun opp => cl1800 opp u191
  have u195 : ¬ P 8028 := fun opp => cl13793 opp u192
  have u196 : ¬ P 2010 := fun opp => cl10627 u33 opp u193
  have u197 : ¬ P 4177 := fun opp => cl1810 u34 u194 opp
  have u198 : ¬ P 8029 := fun opp => cl13796 opp u195
  have u199 : ¬ P 7121 := fun opp => cl10639 u35 opp u197
  have u200 : ¬ P 2581 := fun opp => cl26771 opp u167 u156 arg1 u154 u198 u109
  have u201 : P 2011 := Classical.byContradiction fun opp => cl10636 u199 u196 opp
  have u202 : P 3108 := Classical.byContradiction fun opp => cl25201 u102 u200 opp u156
  have u203 : P 3076 := Classical.byContradiction fun opp => cl25582 u162 u200 opp
  have u204 : P 3428 := Classical.byContradiction fun opp => cl25672 u102 u154 u162 u200 u176 u157 opp
  have u205 : P 2516 := Classical.byContradiction fun opp => cl25740 arg1 u102 u154 u201 opp u162 u200 u188 u176 u157
  have u206 : P 2864 := Classical.byContradiction fun opp => cl25475 arg1 u154 u201 u162 u200 opp u157
  have u207 : P 2706 := Classical.byContradiction fun opp => cl25552 arg1 u154 u201 u162 u200 opp u157
  have u208 : ¬ P 8170 := fun opp => cl14765 opp u202
  have u209 : ¬ P 8206 := fun opp => cl15011 opp u203
  have u210 : ¬ P 8361 := fun opp => cl16061 opp u204
  have u211 : ¬ P 8098 := fun opp => cl14273 opp u205
  have u212 : ¬ P 8084 := fun opp => cl14183 opp u206
  have u213 : ¬ P 8091 := fun opp => cl14228 opp u207
  have u214 : ¬ P 8171 := fun opp => cl14768 opp u208
  have u215 : ¬ P 8207 := fun opp => cl15014 opp u209
  have u216 : ¬ P 8362 := fun opp => cl16064 opp u210
  have u217 : ¬ P 8099 := fun opp => cl14276 opp u211
  have u218 : ¬ P 8085 := fun opp => cl14186 opp u212
  have u219 : ¬ P 8092 := fun opp => cl14231 opp u213
  have u220 : P 8087 := Classical.byContradiction fun opp => cl14338 u50 u49 u45 u44 u48 u47 u46 u43 u42 u218 opp u41 u40 u219 u163 u39 u38 u217 u165 u37 u36
  have u221 : P 8086 := Classical.byContradiction fun opp => cl14198 u220 opp
  have u222 : ¬ P 2880 := fun opp => cl14195 u221 opp
  have u223 : P 3125 := Classical.byContradiction fun opp => cl24870 u154 u222 opp
  have u224 : ¬ P 8172 := fun opp => cl14778 opp u223
  have u225 : ¬ P 8173 := fun opp => cl14780 opp u224
  have u226 : P 3177 := Classical.byContradiction fun opp => cl26809 opp u215 u174 u162 arg4
  have u227 : ¬ P 8156 := fun opp => cl14676 opp u226
  have u228 : ¬ P 8157 := fun opp => cl14678 opp u227
  have u229 : P 8164 := Classical.byContradiction fun opp => cl14830 u65 u64 u61 u62 u63 u60 u57 u58 u59 u228 u181 u56 u55 opp u112 u54 u53 u214 u225 u52 u51
  have u230 : P 8163 := Classical.byContradiction fun opp => cl14723 u229 opp
  have u231 : ¬ P 3209 := fun opp => cl14721 u230 opp
  have u232 : ¬ P 8200 := fun opp => cl14974 opp u231
  have u233 : P 3522 := Classical.byContradiction fun opp => cl25420 u162 u231 opp
  have u234 : P 8193 := Classical.byContradiction fun opp => cl15076 u80 u79 u77 u75 u78 u76 u74 u73 u72 opp u174 u71 u70 u232 u122 u69 u68 u215 u123 u67 u66
  have u235 : ¬ P 8354 := fun opp => cl16016 opp u233
  have u236 : P 8192 := Classical.byContradiction fun opp => cl14924 u234 opp
  have u237 : ¬ P 8355 := fun opp => cl16019 opp u235
  have u238 : ¬ P 3289 := fun opp => cl14922 u236 opp
  have u239 : P 8348 := Classical.byContradiction fun opp => cl16126 u95 u94 u91 u90 u93 u92 u88 u87 u89 opp u182 u86 u85 u237 u120 u84 u83 u216 u118 u82 u81
  have u240 : P 3544 := Classical.byContradiction fun opp => cl25079 u238 opp
  have u241 : P 8347 := Classical.byContradiction fun opp => cl15974 u239 opp
  exact cl15971 u241 u240

theorem rup26811 (P : Nat → Prop)
    (cl18673 : C18673 P)
    (cl25650 : C25650 P)
    (cl24971 : C24971 P)
    (cl25648 : C25648 P)
    (cl25652 : C25652 P)
    (cl25646 : C25646 P)
    (cl25685 : C25685 P)
    (cl25687 : C25687 P)
    (cl25728 : C25728 P)
    (cl25004 : C25004 P)
    (cl25005 : C25005 P)
    (cl25082 : C25082 P)
    (cl25083 : C25083 P)
    (cl24996 : C24996 P)
    (cl24997 : C24997 P)
    (cl18686 : C18686 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl16475 : C16475 P)
    (cl24853 : C24853 P)
    (cl18704 : C18704 P)
    (cl25194 : C25194 P)
    (cl25391 : C25391 P)
    (cl13446 : C13446 P)
    (cl13448 : C13448 P)
    (cl24913 : C24913 P)
    (cl13536 : C13536 P)
    (cl13538 : C13538 P)
    (cl26799 : C26799 P)
    (cl25272 : C25272 P)
    (cl13491 : C13491 P)
    (cl13493 : C13493 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13458 : C13458 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl16476 : C16476 P)
    (cl26806 : C26806 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24860 : C24860 P)
    (cl15536 : C15536 P)
    (cl15539 : C15539 P)
    (cl24925 : C24925 P)
    (cl25008 : C25008 P)
    (cl26797 : C26797 P)
    (cl15581 : C15581 P)
    (cl16438 : C16438 P)
    (cl15584 : C15584 P)
    (cl16400 : C16400 P)
    (cl26758 : C26758 P)
    (cl16397 : C16397 P)
    (cl15500 : C15500 P)
    (cl18713 : C18713 P)
    : C26811 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u1 : ¬ P 7967 := fun opp => cl25650 opp
  have u2 : ¬ P 7968 := fun opp => cl24971 opp
  have u3 : ¬ P 7970 := fun opp => cl25648 opp
  have u4 : ¬ P 7963 := fun opp => cl25652 opp
  have u5 : ¬ P 7974 := fun opp => cl25646 opp
  have u6 : ¬ P 7972 := fun opp => cl25685 opp
  have u7 : ¬ P 7965 := fun opp => cl25687 opp
  have u8 : ¬ P 7975 := fun opp => cl25728 opp
  have u9 : ¬ P 7981 := fun opp => cl25004 opp
  have u10 : ¬ P 7982 := fun opp => cl25005 opp
  have u11 : ¬ P 7988 := fun opp => cl25082 opp
  have u12 : ¬ P 7989 := fun opp => cl25083 opp
  have u13 : ¬ P 7995 := fun opp => cl24996 opp
  have u14 : ¬ P 7996 := fun opp => cl24997 opp
  have u15 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u16 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg4
  have u17 : ¬ P 7985 := fun opp => cl13502 opp u16
  have u18 : ¬ P 7986 := fun opp => cl13505 opp u17
  have u19 : ¬ P 3170 := fun opp => cl16475 arg1 opp
  have u20 : P 2643 := Classical.byContradiction fun opp => cl24853 opp u19
  have u21 : ¬ P 2642 := fun opp => cl18704 u20 opp
  have u22 : P 3097 := Classical.byContradiction fun opp => cl25194 u21 opp
  have u23 : P 2505 := Classical.byContradiction fun opp => cl25391 u22 opp
  have u24 : ¬ P 7976 := fun opp => cl13446 opp u23
  have u25 : ¬ P 7977 := fun opp => cl13448 opp u24
  have u26 : P 2569 := Classical.byContradiction fun opp => cl24913 u22 opp
  have u27 : ¬ P 7990 := fun opp => cl13536 opp u26
  have u28 : ¬ P 7991 := fun opp => cl13538 opp u27
  have u29 : ¬ P 7993 := fun opp => cl26799 opp arg4
  have u30 : P 2537 := Classical.byContradiction fun opp => cl25272 u22 opp
  have u31 : ¬ P 7983 := fun opp => cl13491 opp u30
  have u32 : ¬ P 7984 := fun opp => cl13493 opp u31
  have u33 : P 7979 := Classical.byContradiction fun opp => cl13600 u0 u4 u7 u1 u2 u3 u6 u5 u8 u25 opp u9 u10 u32 u18 u11 u12 u28 u29 u13 u14
  have u34 : P 7978 := Classical.byContradiction fun opp => cl13460 u33 opp
  have u35 : ¬ P 2521 := fun opp => cl13458 u34 opp
  have u36 : ¬ P 8411 := fun opp => cl16410 opp u20
  have u37 : ¬ P 8412 := fun opp => cl16412 opp u36
  have u38 : ¬ P 3171 := fun opp => cl16476 arg1 opp
  have u39 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg4
  have u40 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg4
  have u41 : ¬ P 8021 := fun opp => cl13748 opp u40
  have u42 : ¬ P 8022 := fun opp => cl13751 opp u41
  have u43 : P 3432 := Classical.byContradiction fun opp => cl24860 arg4 opp
  have u44 : ¬ P 8284 := fun opp => cl15536 opp u43
  have u45 : ¬ P 8285 := fun opp => cl15539 opp u44
  have u46 : ¬ P 2585 := fun opp => cl24925 opp arg0
  have u47 : P 3464 := Classical.byContradiction fun opp => cl25008 arg0 opp
  have u48 : ¬ P 8406 := fun opp => cl26797 opp u20 u39 u35 u46 u42
  have u49 : ¬ P 8291 := fun opp => cl15581 opp u47
  have u50 : P 8410 := Classical.byContradiction fun opp => cl16438 u15 u48 arg2 opp u37 arg3
  have u51 : ¬ P 8292 := fun opp => cl15584 opp u49
  have u52 : P 8409 := Classical.byContradiction fun opp => cl16400 u50 opp
  have u53 : P 8278 := Classical.byContradiction fun opp => cl26758 u19 u51 opp u45
  have u54 : ¬ P 2800 := fun opp => cl16397 u52 opp
  have u55 : P 3412 := Classical.byContradiction fun opp => cl15500 u53 opp
  exact cl18713 u55 u54 u38

theorem rup26812 (P : Nat → Prop)
    (cl25153 : C25153 P)
    (cl25351 : C25351 P)
    (cl25338 : C25338 P)
    (cl25494 : C25494 P)
    (cl25067 : C25067 P)
    (cl25066 : C25066 P)
    (cl25529 : C25529 P)
    (cl25458 : C25458 P)
    (cl24964 : C24964 P)
    (cl25361 : C25361 P)
    (cl25289 : C25289 P)
    (cl25017 : C25017 P)
    (cl24910 : C24910 P)
    (cl24948 : C24948 P)
    (cl18684 : C18684 P)
    (cl25283 : C25283 P)
    (cl25412 : C25412 P)
    (cl25398 : C25398 P)
    (cl25522 : C25522 P)
    (cl25252 : C25252 P)
    (cl25251 : C25251 P)
    (cl25619 : C25619 P)
    (cl25618 : C25618 P)
    (cl25581 : C25581 P)
    (cl25329 : C25329 P)
    (cl25311 : C25311 P)
    (cl25271 : C25271 P)
    (cl24909 : C24909 P)
    (cl24912 : C24912 P)
    (cl18679 : C18679 P)
    (cl24860 : C24860 P)
    (cl18695 : C18695 P)
    (cl16081 : C16081 P)
    (cl25134 : C25134 P)
    (cl16036 : C16036 P)
    (cl24959 : C24959 P)
    (cl14986 : C14986 P)
    (cl15031 : C15031 P)
    (cl14974 : C14974 P)
    (cl24939 : C24939 P)
    (cl25420 : C25420 P)
    (cl25334 : C25334 P)
    (cl25390 : C25390 P)
    (cl16016 : C16016 P)
    (cl15011 : C15011 P)
    (cl16061 : C16061 P)
    (cl16019 : C16019 P)
    (cl15014 : C15014 P)
    (cl16064 : C16064 P)
    (cl16126 : C16126 P)
    (cl15076 : C15076 P)
    (cl15974 : C15974 P)
    (cl14924 : C14924 P)
    (cl15971 : C15971 P)
    (cl14922 : C14922 P)
    (cl25079 : C25079 P)
    : C26812 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : ¬ P 8367 := fun opp => cl25153 opp
  have u1 : ¬ P 8366 := fun opp => cl25351 opp
  have u2 : ¬ P 8360 := fun opp => cl25338 opp
  have u3 : ¬ P 8359 := fun opp => cl25494 opp
  have u4 : ¬ P 8353 := fun opp => cl25067 opp
  have u5 : ¬ P 8352 := fun opp => cl25066 opp
  have u6 : ¬ P 8345 := fun opp => cl25529 opp
  have u7 : ¬ P 8343 := fun opp => cl25458 opp
  have u8 : ¬ P 8346 := fun opp => cl24964 opp
  have u9 : ¬ P 8338 := fun opp => cl25361 opp
  have u10 : ¬ P 8336 := fun opp => cl25289 opp
  have u11 : ¬ P 8341 := fun opp => cl25017 opp
  have u12 : ¬ P 8339 := fun opp => cl24910 opp
  have u13 : ¬ P 8334 := fun opp => cl24948 opp
  have u14 : P 8368 := Classical.byContradiction fun opp => cl18684 opp
  have u15 : ¬ P 8212 := fun opp => cl25283 opp
  have u16 : ¬ P 8211 := fun opp => cl25412 opp
  have u17 : ¬ P 8205 := fun opp => cl25398 opp
  have u18 : ¬ P 8204 := fun opp => cl25522 opp
  have u19 : ¬ P 8198 := fun opp => cl25252 opp
  have u20 : ¬ P 8197 := fun opp => cl25251 opp
  have u21 : ¬ P 8191 := fun opp => cl25619 opp
  have u22 : ¬ P 8190 := fun opp => cl25618 opp
  have u23 : ¬ P 8188 := fun opp => cl25581 opp
  have u24 : ¬ P 8183 := fun opp => cl25329 opp
  have u25 : ¬ P 8186 := fun opp => cl25311 opp
  have u26 : ¬ P 8181 := fun opp => cl25271 opp
  have u27 : ¬ P 8184 := fun opp => cl24909 opp
  have u28 : ¬ P 8179 := fun opp => cl24912 opp
  have u29 : P 8213 := Classical.byContradiction fun opp => cl18679 opp
  have u30 : P 3432 := Classical.byContradiction fun opp => cl24860 arg4 opp
  have u31 : ¬ P 3433 := fun opp => cl18695 opp u30
  have u32 : ¬ P 8364 := fun opp => cl16081 opp u31
  have u33 : ¬ P 3529 := fun opp => cl25134 opp arg4
  have u34 : ¬ P 8357 := fun opp => cl16036 opp u33
  have u35 : ¬ P 3225 := fun opp => cl24959 opp arg4
  have u36 : ¬ P 8202 := fun opp => cl14986 opp u35
  have u37 : ¬ P 8209 := fun opp => cl15031 opp arg4
  have u38 : ¬ P 8200 := fun opp => cl14974 opp arg0
  have u39 : P 3108 := Classical.byContradiction fun opp => cl24939 opp arg0
  have u40 : P 3522 := Classical.byContradiction fun opp => cl25420 arg3 arg0 opp
  have u41 : P 3076 := Classical.byContradiction fun opp => cl25334 u39 arg3 opp
  have u42 : P 3428 := Classical.byContradiction fun opp => cl25390 u39 arg3 opp
  have u43 : ¬ P 8354 := fun opp => cl16016 opp u40
  have u44 : ¬ P 8206 := fun opp => cl15011 opp u41
  have u45 : ¬ P 8361 := fun opp => cl16061 opp u42
  have u46 : ¬ P 8355 := fun opp => cl16019 opp u43
  have u47 : ¬ P 8207 := fun opp => cl15014 opp u44
  have u48 : ¬ P 8362 := fun opp => cl16064 opp u45
  have u49 : P 8348 := Classical.byContradiction fun opp => cl16126 u14 u13 u10 u9 u12 u11 u7 u6 u8 opp arg1 u5 u4 u46 u34 u3 u2 u48 u32 u1 u0
  have u50 : P 8193 := Classical.byContradiction fun opp => cl15076 u29 u28 u26 u24 u27 u25 u23 u22 u21 opp arg2 u20 u19 u38 u36 u18 u17 u47 u37 u16 u15
  have u51 : P 8347 := Classical.byContradiction fun opp => cl15974 u49 opp
  have u52 : P 8192 := Classical.byContradiction fun opp => cl14924 u50 opp
  have u53 : ¬ P 3544 := fun opp => cl15971 u51 opp
  have u54 : ¬ P 3289 := fun opp => cl14922 u52 opp
  exact cl25079 u54 u53

theorem rup26813 (P : Nat → Prop)
    (cl25153 : C25153 P)
    (cl25351 : C25351 P)
    (cl25338 : C25338 P)
    (cl25494 : C25494 P)
    (cl25067 : C25067 P)
    (cl25066 : C25066 P)
    (cl25529 : C25529 P)
    (cl25458 : C25458 P)
    (cl24964 : C24964 P)
    (cl25361 : C25361 P)
    (cl25289 : C25289 P)
    (cl25017 : C25017 P)
    (cl24910 : C24910 P)
    (cl24948 : C24948 P)
    (cl18684 : C18684 P)
    (cl24860 : C24860 P)
    (cl18695 : C18695 P)
    (cl16081 : C16081 P)
    (cl25134 : C25134 P)
    (cl16036 : C16036 P)
    (cl25079 : C25079 P)
    (cl25195 : C25195 P)
    (cl15971 : C15971 P)
    (cl24905 : C24905 P)
    (cl16016 : C16016 P)
    (cl15974 : C15974 P)
    (cl16061 : C16061 P)
    (cl16019 : C16019 P)
    (cl16064 : C16064 P)
    (cl16126 : C16126 P)
    : C26813 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 8367 := fun opp => cl25153 opp
  have u1 : ¬ P 8366 := fun opp => cl25351 opp
  have u2 : ¬ P 8360 := fun opp => cl25338 opp
  have u3 : ¬ P 8359 := fun opp => cl25494 opp
  have u4 : ¬ P 8353 := fun opp => cl25067 opp
  have u5 : ¬ P 8352 := fun opp => cl25066 opp
  have u6 : ¬ P 8345 := fun opp => cl25529 opp
  have u7 : ¬ P 8343 := fun opp => cl25458 opp
  have u8 : ¬ P 8346 := fun opp => cl24964 opp
  have u9 : ¬ P 8338 := fun opp => cl25361 opp
  have u10 : ¬ P 8336 := fun opp => cl25289 opp
  have u11 : ¬ P 8341 := fun opp => cl25017 opp
  have u12 : ¬ P 8339 := fun opp => cl24910 opp
  have u13 : ¬ P 8334 := fun opp => cl24948 opp
  have u14 : P 8368 := Classical.byContradiction fun opp => cl18684 opp
  have u15 : P 3432 := Classical.byContradiction fun opp => cl24860 arg2 opp
  have u16 : ¬ P 3433 := fun opp => cl18695 opp u15
  have u17 : ¬ P 8364 := fun opp => cl16081 opp u16
  have u18 : ¬ P 3529 := fun opp => cl25134 opp arg2
  have u19 : ¬ P 8357 := fun opp => cl16036 opp u18
  have u20 : P 3544 := Classical.byContradiction fun opp => cl25079 arg0 opp
  have u21 : P 3522 := Classical.byContradiction fun opp => cl25195 arg0 opp
  have u22 : ¬ P 8347 := fun opp => cl15971 opp u20
  have u23 : P 3428 := Classical.byContradiction fun opp => cl24905 u20 opp
  have u24 : ¬ P 8354 := fun opp => cl16016 opp u21
  have u25 : ¬ P 8348 := fun opp => cl15974 opp u22
  have u26 : ¬ P 8361 := fun opp => cl16061 opp u23
  have u27 : ¬ P 8355 := fun opp => cl16019 opp u24
  have u28 : ¬ P 8362 := fun opp => cl16064 opp u26
  exact cl16126 u14 u13 u10 u9 u12 u11 u7 u6 u8 u25 arg1 u5 u4 u27 u19 u3 u2 u28 u17 u1 u0

theorem rup26814 (P : Nat → Prop)
    (cl24478 : C24478 P)
    (cl23363 : C23363 P)
    (cl18670 : C18670 P)
    (cl25293 : C25293 P)
    (cl9424 : C9424 P)
    (cl1819 : C1819 P)
    (cl25490 : C25490 P)
    (cl25491 : C25491 P)
    (cl25486 : C25486 P)
    (cl25600 : C25600 P)
    (cl13205 : C13205 P)
    (cl13193 : C13193 P)
    (cl13158 : C13158 P)
    (cl13173 : C13173 P)
    (cl13208 : C13208 P)
    (cl13196 : C13196 P)
    (cl13160 : C13160 P)
    (cl13222 : C13222 P)
    : C26814 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 6717 := Classical.byContradiction fun opp => cl24478 opp
  have u1 : P 4182 := Classical.byContradiction fun opp => cl23363 opp
  have u2 : P 7939 := Classical.byContradiction fun opp => cl18670 opp
  have u3 : P 1952 := Classical.byContradiction fun opp => cl25293 opp arg0 arg6 arg5
  have u4 : P 1651 := Classical.byContradiction fun opp => cl9424 u0 u3 opp
  have u5 : P 1648 := Classical.byContradiction fun opp => cl1819 u1 opp u4
  have u6 : P 2114 := Classical.byContradiction fun opp => cl25490 u5 opp arg4 arg0
  have u7 : P 2192 := Classical.byContradiction fun opp => cl25491 u5 opp arg4 arg0
  have u8 : P 2265 := Classical.byContradiction fun opp => cl25486 arg3 u5 opp arg4 arg0 arg6 arg1
  have u9 : ¬ P 2282 := fun opp => cl25600 arg3 opp u5 arg4 arg0 arg6 arg1
  have u10 : ¬ P 7937 := fun opp => cl13205 opp u6
  have u11 : ¬ P 7935 := fun opp => cl13193 opp u7
  have u12 : ¬ P 7929 := fun opp => cl13158 opp u8
  have u13 : ¬ P 7932 := fun opp => cl13173 opp u9
  have u14 : ¬ P 7938 := fun opp => cl13208 opp u10
  have u15 : ¬ P 7936 := fun opp => cl13196 opp u11
  have u16 : ¬ P 7930 := fun opp => cl13160 opp u12
  exact cl13222 u2 u16 u13 arg2 u15 u14

theorem rup26815 (P : Nat → Prop)
    (cl18673 : C18673 P)
    (cl25650 : C25650 P)
    (cl24971 : C24971 P)
    (cl25648 : C25648 P)
    (cl25652 : C25652 P)
    (cl25646 : C25646 P)
    (cl25685 : C25685 P)
    (cl25687 : C25687 P)
    (cl25728 : C25728 P)
    (cl25004 : C25004 P)
    (cl25005 : C25005 P)
    (cl25082 : C25082 P)
    (cl25083 : C25083 P)
    (cl24996 : C24996 P)
    (cl24997 : C24997 P)
    (cl18686 : C18686 P)
    (cl18681 : C18681 P)
    (cl24478 : C24478 P)
    (cl23363 : C23363 P)
    (cl24976 : C24976 P)
    (cl25051 : C25051 P)
    (cl25041 : C25041 P)
    (cl25223 : C25223 P)
    (cl24974 : C24974 P)
    (cl24986 : C24986 P)
    (cl25643 : C25643 P)
    (cl25514 : C25514 P)
    (cl25489 : C25489 P)
    (cl25451 : C25451 P)
    (cl25449 : C25449 P)
    (cl25214 : C25214 P)
    (cl25035 : C25035 P)
    (cl25216 : C25216 P)
    (cl18676 : C18676 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl18704 : C18704 P)
    (cl25194 : C25194 P)
    (cl25391 : C25391 P)
    (cl13446 : C13446 P)
    (cl13448 : C13448 P)
    (cl24913 : C24913 P)
    (cl13536 : C13536 P)
    (cl13538 : C13538 P)
    (cl26799 : C26799 P)
    (cl25272 : C25272 P)
    (cl13491 : C13491 P)
    (cl13493 : C13493 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13458 : C13458 P)
    (cl24887 : C24887 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl14688 : C14688 P)
    (cl14690 : C14690 P)
    (cl26808 : C26808 P)
    (cl15371 : C15371 P)
    (cl15374 : C15374 P)
    (cl18703 : C18703 P)
    (cl14247 : C14247 P)
    (cl14292 : C14292 P)
    (cl25286 : C25286 P)
    (cl15335 : C15335 P)
    (cl15338 : C15338 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl26806 : C26806 P)
    (cl26779 : C26779 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl14777 : C14777 P)
    (cl14778 : C14778 P)
    (cl24885 : C24885 P)
    (cl13793 : C13793 P)
    (cl13796 : C13796 P)
    (cl26814 : C26814 P)
    (cl16397 : C16397 P)
    (cl16400 : C16400 P)
    (cl16438 : C16438 P)
    (cl16376 : C16376 P)
    (cl16377 : C16377 P)
    (cl16380 : C16380 P)
    (cl16373 : C16373 P)
    (cl16374 : C16374 P)
    (cl24870 : C24870 P)
    (cl15327 : C15327 P)
    (cl26771 : C26771 P)
    (cl14195 : C14195 P)
    (cl15388 : C15388 P)
    (cl25729 : C25729 P)
    (cl14198 : C14198 P)
    (cl15350 : C15350 P)
    (cl14273 : C14273 P)
    (cl15347 : C15347 P)
    (cl14276 : C14276 P)
    (cl25240 : C25240 P)
    (cl9424 : C9424 P)
    (cl1819 : C1819 P)
    (cl25503 : C25503 P)
    (cl25504 : C25504 P)
    (cl14228 : C14228 P)
    (cl14183 : C14183 P)
    (cl14231 : C14231 P)
    (cl14186 : C14186 P)
    (cl14338 : C14338 P)
    : C26815 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8
  have u0 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u1 : ¬ P 7967 := fun opp => cl25650 opp
  have u2 : ¬ P 7968 := fun opp => cl24971 opp
  have u3 : ¬ P 7970 := fun opp => cl25648 opp
  have u4 : ¬ P 7963 := fun opp => cl25652 opp
  have u5 : ¬ P 7974 := fun opp => cl25646 opp
  have u6 : ¬ P 7972 := fun opp => cl25685 opp
  have u7 : ¬ P 7965 := fun opp => cl25687 opp
  have u8 : ¬ P 7975 := fun opp => cl25728 opp
  have u9 : ¬ P 7981 := fun opp => cl25004 opp
  have u10 : ¬ P 7982 := fun opp => cl25005 opp
  have u11 : ¬ P 7988 := fun opp => cl25082 opp
  have u12 : ¬ P 7989 := fun opp => cl25083 opp
  have u13 : ¬ P 7995 := fun opp => cl24996 opp
  have u14 : ¬ P 7996 := fun opp => cl24997 opp
  have u15 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u16 : P 8260 := Classical.byContradiction fun opp => cl18681 opp
  have u17 : P 6717 := Classical.byContradiction fun opp => cl24478 opp
  have u18 : P 4182 := Classical.byContradiction fun opp => cl23363 opp
  have u19 : ¬ P 8104 := fun opp => cl24976 opp
  have u20 : ¬ P 8103 := fun opp => cl25051 opp
  have u21 : ¬ P 8097 := fun opp => cl25041 opp
  have u22 : ¬ P 8096 := fun opp => cl25223 opp
  have u23 : ¬ P 8090 := fun opp => cl24974 opp
  have u24 : ¬ P 8089 := fun opp => cl24986 opp
  have u25 : ¬ P 8083 := fun opp => cl25643 opp
  have u26 : ¬ P 8082 := fun opp => cl25514 opp
  have u27 : ¬ P 8075 := fun opp => cl25489 opp
  have u28 : ¬ P 8073 := fun opp => cl25451 opp
  have u29 : ¬ P 8080 := fun opp => cl25449 opp
  have u30 : ¬ P 8078 := fun opp => cl25214 opp
  have u31 : ¬ P 8076 := fun opp => cl25035 opp
  have u32 : ¬ P 8071 := fun opp => cl25216 opp
  have u33 : P 8105 := Classical.byContradiction fun opp => cl18676 opp
  have u34 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg8
  have u35 : ¬ P 7985 := fun opp => cl13502 opp u34
  have u36 : ¬ P 7986 := fun opp => cl13505 opp u35
  have u37 : ¬ P 2642 := fun opp => cl18704 arg3 opp
  have u38 : P 3097 := Classical.byContradiction fun opp => cl25194 u37 opp
  have u39 : P 2505 := Classical.byContradiction fun opp => cl25391 u38 opp
  have u40 : ¬ P 7976 := fun opp => cl13446 opp u39
  have u41 : ¬ P 7977 := fun opp => cl13448 opp u40
  have u42 : P 2569 := Classical.byContradiction fun opp => cl24913 u38 opp
  have u43 : ¬ P 7990 := fun opp => cl13536 opp u42
  have u44 : ¬ P 7991 := fun opp => cl13538 opp u43
  have u45 : ¬ P 7993 := fun opp => cl26799 opp arg8
  have u46 : P 2537 := Classical.byContradiction fun opp => cl25272 u38 opp
  have u47 : ¬ P 7983 := fun opp => cl13491 opp u46
  have u48 : ¬ P 7984 := fun opp => cl13493 opp u47
  have u49 : P 7979 := Classical.byContradiction fun opp => cl13600 u0 u4 u7 u1 u2 u3 u6 u5 u8 u41 opp u9 u10 u48 u36 u11 u12 u44 u45 u13 u14
  have u50 : P 7978 := Classical.byContradiction fun opp => cl13460 u49 opp
  have u51 : ¬ P 2521 := fun opp => cl13458 u50 opp
  have u52 : P 2712 := Classical.byContradiction fun opp => cl24887 u51 opp
  have u53 : ¬ P 8014 := fun opp => cl13703 opp u52
  have u54 : ¬ P 8015 := fun opp => cl13706 opp u53
  have u55 : ¬ P 8158 := fun opp => cl14688 opp arg2
  have u56 : ¬ P 8159 := fun opp => cl14690 opp u55
  have u57 : P 2500 := Classical.byContradiction fun opp => cl26808 opp u56 u54 arg8
  have u58 : ¬ P 8258 := fun opp => cl15371 opp u57
  have u59 : ¬ P 8259 := fun opp => cl15374 opp u58
  have u60 : ¬ P 2713 := fun opp => cl18703 opp u52
  have u61 : ¬ P 8094 := fun opp => cl14247 opp u60
  have u62 : ¬ P 8101 := fun opp => cl14292 opp u51
  have u63 : P 2974 := Classical.byContradiction fun opp => cl25286 opp arg8 arg4
  have u64 : ¬ P 8252 := fun opp => cl15335 opp u63
  have u65 : ¬ P 8253 := fun opp => cl15338 opp u64
  have u66 : ¬ P 8411 := fun opp => cl16410 opp arg3
  have u67 : ¬ P 8412 := fun opp => cl16412 opp u66
  have u68 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg8
  have u69 : P 2691 := Classical.byContradiction fun opp => cl26779 opp u68
  have u70 : ¬ P 8256 := fun opp => cl15360 opp u69
  have u71 : ¬ P 8257 := fun opp => cl15362 opp u70
  have u72 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg8
  have u73 : ¬ P 8021 := fun opp => cl13748 opp u72
  have u74 : ¬ P 8022 := fun opp => cl13751 opp u73
  have u75 : ¬ P 3124 := fun opp => cl14777 arg0 opp
  have u76 : ¬ P 3125 := fun opp => cl14778 arg0 opp
  have u77 : P 2596 := Classical.byContradiction fun opp => cl24885 opp u76
  have u78 : ¬ P 8028 := fun opp => cl13793 opp u77
  have u79 : ¬ P 8029 := fun opp => cl13796 opp u78
  have u80 : P 2800 := Classical.byContradiction fun opp => cl26814 opp u75 arg1 arg2 u51 arg4 arg8
  have u81 : ¬ P 8409 := fun opp => cl16397 opp u80
  have u82 : ¬ P 8410 := fun opp => cl16400 opp u81
  have u83 : P 8406 := Classical.byContradiction fun opp => cl16438 u15 opp arg6 u82 u67 arg7
  have u84 : P 8405 := Classical.byContradiction fun opp => cl16376 u83 opp
  have u85 : P 3369 := Classical.byContradiction fun opp => cl16377 u83 opp
  have u86 : P 3376 := Classical.byContradiction fun opp => cl16380 u83 opp
  have u87 : ¬ P 3370 := fun opp => cl16373 u84 opp
  have u88 : ¬ P 3371 := fun opp => cl16374 u84 opp
  have u89 : P 2880 := Classical.byContradiction fun opp => cl24870 u85 opp u76
  have u90 : ¬ P 8251 := fun opp => cl15327 opp u87
  have u91 : ¬ P 2581 := fun opp => cl26771 opp u54 u87 arg5 u85 u79 u74
  have u92 : ¬ P 8086 := fun opp => cl14195 opp u89
  have u93 : P 8255 := Classical.byContradiction fun opp => cl15388 u16 u90 u65 opp u71 u59
  have u94 : P 2516 := Classical.byContradiction fun opp => cl25729 arg5 u68 u85 arg3 opp u51 u91 u88
  have u95 : ¬ P 8087 := fun opp => cl14198 opp u92
  have u96 : P 8254 := Classical.byContradiction fun opp => cl15350 u93 opp
  have u97 : ¬ P 8098 := fun opp => cl14273 opp u94
  have u98 : ¬ P 2848 := fun opp => cl15347 u96 opp
  have u99 : ¬ P 8099 := fun opp => cl14276 opp u97
  have u100 : P 1952 := Classical.byContradiction fun opp => cl25240 opp u98 arg8 arg4
  have u101 : P 1651 := Classical.byContradiction fun opp => cl9424 u17 u100 opp
  have u102 : P 1648 := Classical.byContradiction fun opp => cl1819 u18 opp u101
  have u103 : P 2706 := Classical.byContradiction fun opp => cl25503 u86 u85 u102 u51 u91 opp u98 u88
  have u104 : P 2864 := Classical.byContradiction fun opp => cl25504 u86 u85 u102 u51 u91 u98 opp u88
  have u105 : ¬ P 8091 := fun opp => cl14228 opp u103
  have u106 : ¬ P 8084 := fun opp => cl14183 opp u104
  have u107 : ¬ P 8092 := fun opp => cl14231 opp u105
  have u108 : ¬ P 8085 := fun opp => cl14186 opp u106
  exact cl14338 u33 u32 u28 u27 u31 u30 u29 u26 u25 u108 u95 u24 u23 u107 u61 u22 u21 u99 u62 u20 u19

theorem rup26816 (P : Nat → Prop)
    (cl18681 : C18681 P)
    (cl23363 : C23363 P)
    (cl24478 : C24478 P)
    (cl24887 : C24887 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl26806 : C26806 P)
    (cl18720 : C18720 P)
    (cl14688 : C14688 P)
    (cl14690 : C14690 P)
    (cl26808 : C26808 P)
    (cl15371 : C15371 P)
    (cl15374 : C15374 P)
    (cl25286 : C25286 P)
    (cl15335 : C15335 P)
    (cl15338 : C15338 P)
    (cl26779 : C26779 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl16376 : C16376 P)
    (cl16377 : C16377 P)
    (cl16373 : C16373 P)
    (cl16374 : C16374 P)
    (cl25266 : C25266 P)
    (cl15327 : C15327 P)
    (cl26771 : C26771 P)
    (cl15388 : C15388 P)
    (cl13796 : C13796 P)
    (cl15350 : C15350 P)
    (cl13793 : C13793 P)
    (cl15347 : C15347 P)
    (cl25154 : C25154 P)
    (cl25240 : C25240 P)
    (cl1819 : C1819 P)
    (cl9424 : C9424 P)
    : C26816 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6
  have u0 : P 8260 := Classical.byContradiction fun opp => cl18681 opp
  have u1 : P 4182 := Classical.byContradiction fun opp => cl23363 opp
  have u2 : P 6717 := Classical.byContradiction fun opp => cl24478 opp
  have u3 : P 2712 := Classical.byContradiction fun opp => cl24887 arg3 opp
  have u4 : ¬ P 8014 := fun opp => cl13703 opp u3
  have u5 : ¬ P 8015 := fun opp => cl13706 opp u4
  have u6 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg6
  have u7 : P 3193 := Classical.byContradiction fun opp => cl18720 u6 arg2 opp
  have u8 : ¬ P 8158 := fun opp => cl14688 opp u7
  have u9 : ¬ P 8159 := fun opp => cl14690 opp u8
  have u10 : P 2500 := Classical.byContradiction fun opp => cl26808 opp u9 u5 arg6
  have u11 : ¬ P 8258 := fun opp => cl15371 opp u10
  have u12 : ¬ P 8259 := fun opp => cl15374 opp u11
  have u13 : P 2974 := Classical.byContradiction fun opp => cl25286 opp arg6 arg4
  have u14 : ¬ P 8252 := fun opp => cl15335 opp u13
  have u15 : ¬ P 8253 := fun opp => cl15338 opp u14
  have u16 : P 2691 := Classical.byContradiction fun opp => cl26779 opp u6
  have u17 : ¬ P 8256 := fun opp => cl15360 opp u16
  have u18 : ¬ P 8257 := fun opp => cl15362 opp u17
  have u19 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg6
  have u20 : ¬ P 8021 := fun opp => cl13748 opp u19
  have u21 : ¬ P 8022 := fun opp => cl13751 opp u20
  have u22 : P 8405 := Classical.byContradiction fun opp => cl16376 arg0 opp
  have u23 : P 3369 := Classical.byContradiction fun opp => cl16377 arg0 opp
  have u24 : ¬ P 3370 := fun opp => cl16373 u22 opp
  have u25 : ¬ P 3371 := fun opp => cl16374 u22 opp
  have u26 : P 2581 := Classical.byContradiction fun opp => cl25266 u6 u23 arg3 opp arg2 arg1
  have u27 : ¬ P 8251 := fun opp => cl15327 opp u24
  have u28 : P 8029 := Classical.byContradiction fun opp => cl26771 u26 u5 u24 arg5 u23 opp u21
  have u29 : P 8255 := Classical.byContradiction fun opp => cl15388 u0 u27 u15 opp u18 u12
  have u30 : P 8028 := Classical.byContradiction fun opp => cl13796 u28 opp
  have u31 : P 8254 := Classical.byContradiction fun opp => cl15350 u29 opp
  have u32 : ¬ P 2596 := fun opp => cl13793 u30 opp
  have u33 : ¬ P 2848 := fun opp => cl15347 u31 opp
  have u34 : ¬ P 1648 := fun opp => cl25154 opp arg3 u32 u33 u25
  have u35 : P 1952 := Classical.byContradiction fun opp => cl25240 opp u33 arg6 arg4
  have u36 : ¬ P 1651 := fun opp => cl1819 u1 u34 opp
  exact cl9424 u2 u35 u36

theorem rup26817 (P : Nat → Prop)
    (cl18673 : C18673 P)
    (cl25650 : C25650 P)
    (cl24971 : C24971 P)
    (cl25648 : C25648 P)
    (cl25652 : C25652 P)
    (cl25646 : C25646 P)
    (cl25685 : C25685 P)
    (cl25687 : C25687 P)
    (cl25728 : C25728 P)
    (cl25004 : C25004 P)
    (cl25005 : C25005 P)
    (cl25082 : C25082 P)
    (cl25083 : C25083 P)
    (cl24996 : C24996 P)
    (cl24997 : C24997 P)
    (cl25153 : C25153 P)
    (cl25351 : C25351 P)
    (cl25338 : C25338 P)
    (cl25494 : C25494 P)
    (cl25067 : C25067 P)
    (cl25066 : C25066 P)
    (cl25529 : C25529 P)
    (cl25458 : C25458 P)
    (cl24964 : C24964 P)
    (cl25361 : C25361 P)
    (cl25289 : C25289 P)
    (cl25017 : C25017 P)
    (cl24910 : C24910 P)
    (cl24948 : C24948 P)
    (cl18684 : C18684 P)
    (cl25175 : C25175 P)
    (cl25174 : C25174 P)
    (cl25426 : C25426 P)
    (cl25425 : C25425 P)
    (cl25307 : C25307 P)
    (cl25306 : C25306 P)
    (cl25625 : C25625 P)
    (cl25614 : C25614 P)
    (cl25615 : C25615 P)
    (cl25541 : C25541 P)
    (cl25333 : C25333 P)
    (cl25331 : C25331 P)
    (cl24877 : C24877 P)
    (cl25212 : C25212 P)
    (cl18678 : C18678 P)
    (cl18686 : C18686 P)
    (cl24978 : C24978 P)
    (cl24990 : C24990 P)
    (cl25179 : C25179 P)
    (cl25178 : C25178 P)
    (cl25087 : C25087 P)
    (cl25086 : C25086 P)
    (cl25682 : C25682 P)
    (cl25608 : C25608 P)
    (cl25606 : C25606 P)
    (cl25604 : C25604 P)
    (cl25572 : C25572 P)
    (cl25516 : C25516 P)
    (cl24922 : C24922 P)
    (cl25518 : C25518 P)
    (cl18674 : C18674 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl18704 : C18704 P)
    (cl25194 : C25194 P)
    (cl25391 : C25391 P)
    (cl13446 : C13446 P)
    (cl13448 : C13448 P)
    (cl24913 : C24913 P)
    (cl13536 : C13536 P)
    (cl13538 : C13538 P)
    (cl26799 : C26799 P)
    (cl25272 : C25272 P)
    (cl13491 : C13491 P)
    (cl13493 : C13493 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13458 : C13458 P)
    (cl26806 : C26806 P)
    (cl18762 : C18762 P)
    (cl15984 : C15984 P)
    (cl15986 : C15986 P)
    (cl18720 : C18720 P)
    (cl14688 : C14688 P)
    (cl14690 : C14690 P)
    (cl24887 : C24887 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl16439 : C16439 P)
    (cl16442 : C16442 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24980 : C24980 P)
    (cl14732 : C14732 P)
    (cl14735 : C14735 P)
    (cl24860 : C24860 P)
    (cl18695 : C18695 P)
    (cl16081 : C16081 P)
    (cl25134 : C25134 P)
    (cl16036 : C16036 P)
    (cl14966 : C14966 P)
    (cl14967 : C14967 P)
    (cl25078 : C25078 P)
    (cl16016 : C16016 P)
    (cl24841 : C24841 P)
    (cl16019 : C16019 P)
    (cl16061 : C16061 P)
    (cl16064 : C16064 P)
    (cl16126 : C16126 P)
    (cl15974 : C15974 P)
    (cl15971 : C15971 P)
    (cl15972 : C15972 P)
    (cl24902 : C24902 P)
    (cl13182 : C13182 P)
    (cl13184 : C13184 P)
    (cl26815 : C26815 P)
    (cl14780 : C14780 P)
    (cl14830 : C14830 P)
    (cl14768 : C14768 P)
    (cl14765 : C14765 P)
    (cl24849 : C24849 P)
    (cl24868 : C24868 P)
    (cl13737 : C13737 P)
    (cl13739 : C13739 P)
    (cl26816 : C26816 P)
    (cl26785 : C26785 P)
    (cl16438 : C16438 P)
    (cl13801 : C13801 P)
    (cl16400 : C16400 P)
    (cl16397 : C16397 P)
    (cl25692 : C25692 P)
    (cl25583 : C25583 P)
    (cl13692 : C13692 P)
    (cl13782 : C13782 P)
    (cl13694 : C13694 P)
    (cl13784 : C13784 P)
    (cl13846 : C13846 P)
    : C26817 P := by
  intro arg0 arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9
  have u0 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u1 : ¬ P 7967 := fun opp => cl25650 opp
  have u2 : ¬ P 7968 := fun opp => cl24971 opp
  have u3 : ¬ P 7970 := fun opp => cl25648 opp
  have u4 : ¬ P 7963 := fun opp => cl25652 opp
  have u5 : ¬ P 7974 := fun opp => cl25646 opp
  have u6 : ¬ P 7972 := fun opp => cl25685 opp
  have u7 : ¬ P 7965 := fun opp => cl25687 opp
  have u8 : ¬ P 7975 := fun opp => cl25728 opp
  have u9 : ¬ P 7981 := fun opp => cl25004 opp
  have u10 : ¬ P 7982 := fun opp => cl25005 opp
  have u11 : ¬ P 7988 := fun opp => cl25082 opp
  have u12 : ¬ P 7989 := fun opp => cl25083 opp
  have u13 : ¬ P 7995 := fun opp => cl24996 opp
  have u14 : ¬ P 7996 := fun opp => cl24997 opp
  have u15 : ¬ P 8367 := fun opp => cl25153 opp
  have u16 : ¬ P 8366 := fun opp => cl25351 opp
  have u17 : ¬ P 8360 := fun opp => cl25338 opp
  have u18 : ¬ P 8359 := fun opp => cl25494 opp
  have u19 : ¬ P 8353 := fun opp => cl25067 opp
  have u20 : ¬ P 8352 := fun opp => cl25066 opp
  have u21 : ¬ P 8345 := fun opp => cl25529 opp
  have u22 : ¬ P 8343 := fun opp => cl25458 opp
  have u23 : ¬ P 8346 := fun opp => cl24964 opp
  have u24 : ¬ P 8338 := fun opp => cl25361 opp
  have u25 : ¬ P 8336 := fun opp => cl25289 opp
  have u26 : ¬ P 8341 := fun opp => cl25017 opp
  have u27 : ¬ P 8339 := fun opp => cl24910 opp
  have u28 : ¬ P 8334 := fun opp => cl24948 opp
  have u29 : P 8368 := Classical.byContradiction fun opp => cl18684 opp
  have u30 : ¬ P 8176 := fun opp => cl25175 opp
  have u31 : ¬ P 8175 := fun opp => cl25174 opp
  have u32 : ¬ P 8169 := fun opp => cl25426 opp
  have u33 : ¬ P 8168 := fun opp => cl25425 opp
  have u34 : ¬ P 8162 := fun opp => cl25307 opp
  have u35 : ¬ P 8161 := fun opp => cl25306 opp
  have u36 : ¬ P 8152 := fun opp => cl25625 opp
  have u37 : ¬ P 8154 := fun opp => cl25614 opp
  have u38 : ¬ P 8155 := fun opp => cl25615 opp
  have u39 : ¬ P 8150 := fun opp => cl25541 opp
  have u40 : ¬ P 8145 := fun opp => cl25333 opp
  have u41 : ¬ P 8147 := fun opp => cl25331 opp
  have u42 : ¬ P 8148 := fun opp => cl24877 opp
  have u43 : ¬ P 8143 := fun opp => cl25212 opp
  have u44 : P 8177 := Classical.byContradiction fun opp => cl18678 opp
  have u45 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u46 : ¬ P 8032 := fun opp => cl24978 opp
  have u47 : ¬ P 8031 := fun opp => cl24990 opp
  have u48 : ¬ P 8025 := fun opp => cl25179 opp
  have u49 : ¬ P 8024 := fun opp => cl25178 opp
  have u50 : ¬ P 8018 := fun opp => cl25087 opp
  have u51 : ¬ P 8017 := fun opp => cl25086 opp
  have u52 : ¬ P 8011 := fun opp => cl25682 opp
  have u53 : ¬ P 8001 := fun opp => cl25608 opp
  have u54 : ¬ P 8008 := fun opp => cl25606 opp
  have u55 : ¬ P 8010 := fun opp => cl25604 opp
  have u56 : ¬ P 8003 := fun opp => cl25572 opp
  have u57 : ¬ P 8006 := fun opp => cl25516 opp
  have u58 : ¬ P 8004 := fun opp => cl24922 opp
  have u59 : ¬ P 7999 := fun opp => cl25518 opp
  have u60 : P 8033 := Classical.byContradiction fun opp => cl18674 opp
  have u61 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg9
  have u62 : ¬ P 7985 := fun opp => cl13502 opp u61
  have u63 : ¬ P 7986 := fun opp => cl13505 opp u62
  have u64 : ¬ P 2642 := fun opp => cl18704 arg4 opp
  have u65 : P 3097 := Classical.byContradiction fun opp => cl25194 u64 opp
  have u66 : P 2505 := Classical.byContradiction fun opp => cl25391 u65 opp
  have u67 : ¬ P 7976 := fun opp => cl13446 opp u66
  have u68 : ¬ P 7977 := fun opp => cl13448 opp u67
  have u69 : P 2569 := Classical.byContradiction fun opp => cl24913 u65 opp
  have u70 : ¬ P 7990 := fun opp => cl13536 opp u69
  have u71 : ¬ P 7991 := fun opp => cl13538 opp u70
  have u72 : ¬ P 7993 := fun opp => cl26799 opp arg9
  have u73 : P 2537 := Classical.byContradiction fun opp => cl25272 u65 opp
  have u74 : ¬ P 7983 := fun opp => cl13491 opp u73
  have u75 : ¬ P 7984 := fun opp => cl13493 opp u74
  have u76 : P 7979 := Classical.byContradiction fun opp => cl13600 u0 u4 u7 u1 u2 u3 u6 u5 u8 u68 opp u9 u10 u75 u63 u11 u12 u71 u72 u13 u14
  have u77 : P 7978 := Classical.byContradiction fun opp => cl13460 u76 opp
  have u78 : ¬ P 2521 := fun opp => cl13458 u77 opp
  have u79 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg9
  have u80 : P 3561 := Classical.byContradiction fun opp => cl18762 u79 u78 arg3 opp
  have u81 : ¬ P 8349 := fun opp => cl15984 opp u80
  have u82 : ¬ P 8350 := fun opp => cl15986 opp u81
  have u83 : P 3193 := Classical.byContradiction fun opp => cl18720 u79 arg3 opp
  have u84 : ¬ P 8158 := fun opp => cl14688 opp u83
  have u85 : ¬ P 8159 := fun opp => cl14690 opp u84
  have u86 : P 2712 := Classical.byContradiction fun opp => cl24887 u78 opp
  have u87 : ¬ P 8014 := fun opp => cl13703 opp u86
  have u88 : ¬ P 8015 := fun opp => cl13706 opp u87
  have u89 : ¬ P 8411 := fun opp => cl16410 opp arg4
  have u90 : ¬ P 8412 := fun opp => cl16412 opp u89
  have u91 : ¬ P 8407 := fun opp => cl16385 opp arg7
  have u92 : ¬ P 8408 := fun opp => cl16388 opp u91
  have u93 : ¬ P 8416 := fun opp => cl16439 opp u79
  have u94 : ¬ P 8417 := fun opp => cl16442 opp u93
  have u95 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg9
  have u96 : ¬ P 8021 := fun opp => cl13748 opp u95
  have u97 : ¬ P 8022 := fun opp => cl13751 opp u96
  have u98 : P 3224 := Classical.byContradiction fun opp => cl24980 arg9 opp
  have u99 : ¬ P 8165 := fun opp => cl14732 opp u98
  have u100 : ¬ P 8166 := fun opp => cl14735 opp u99
  have u101 : P 3432 := Classical.byContradiction fun opp => cl24860 arg9 opp
  have u102 : ¬ P 3433 := fun opp => cl18695 opp u101
  have u103 : ¬ P 8364 := fun opp => cl16081 opp u102
  have u104 : ¬ P 3529 := fun opp => cl25134 opp arg9
  have u105 : ¬ P 8357 := fun opp => cl16036 opp u104
  have u106 : ¬ P 3218 := fun opp => cl14966 arg0 opp
  have u107 : ¬ P 3219 := fun opp => cl14967 arg0 opp
  have u108 : P 3522 := Classical.byContradiction fun opp => cl25078 u107 opp
  have u109 : ¬ P 8354 := fun opp => cl16016 opp u108
  have u110 : P 3428 := Classical.byContradiction fun opp => cl24841 u108 opp
  have u111 : ¬ P 8355 := fun opp => cl16019 opp u109
  have u112 : ¬ P 8361 := fun opp => cl16061 opp u110
  have u113 : ¬ P 8362 := fun opp => cl16064 opp u112
  have u114 : P 8348 := Classical.byContradiction fun opp => cl16126 u29 u28 u25 u24 u27 u26 u22 u21 u23 opp u82 u20 u19 u111 u105 u18 u17 u113 u103 u16 u15
  have u115 : P 8347 := Classical.byContradiction fun opp => cl15974 u114 opp
  have u116 : ¬ P 3544 := fun opp => cl15971 u115 opp
  have u117 : ¬ P 3545 := fun opp => cl15972 u115 opp
  have u118 : P 2297 := Classical.byContradiction fun opp => cl24902 opp u106 u117
  have u119 : ¬ P 7933 := fun opp => cl13182 opp u118
  have u120 : ¬ P 7934 := fun opp => cl13184 opp u119
  have u121 : ¬ P 8172 := fun opp => cl26815 opp u120 u83 arg4 arg5 arg6 u92 arg8 arg9
  have u122 : ¬ P 8173 := fun opp => cl14780 opp u121
  have u123 : P 8171 := Classical.byContradiction fun opp => cl14830 u44 u43 u40 u41 u42 u39 u36 u37 u38 arg1 u85 u35 u34 arg2 u100 u33 u32 opp u122 u31 u30
  have u124 : P 8170 := Classical.byContradiction fun opp => cl14768 u123 opp
  have u125 : ¬ P 3108 := fun opp => cl14765 u124 opp
  have u126 : ¬ P 2580 := fun opp => cl24849 opp u125
  have u127 : P 2729 := Classical.byContradiction fun opp => cl24868 u126 opp
  have u128 : ¬ P 8019 := fun opp => cl13737 opp u127
  have u129 : ¬ P 8020 := fun opp => cl13739 opp u128
  have u130 : ¬ P 8406 := fun opp => cl26816 opp u125 arg3 u78 arg5 arg6 arg9
  have u131 : ¬ P 2595 := fun opp => cl26785 u94 arg7 u130 arg8 opp arg9
  have u132 : P 8410 := Classical.byContradiction fun opp => cl16438 u45 u130 u92 opp u90 arg8
  have u133 : ¬ P 8029 := fun opp => cl13801 opp u131
  have u134 : P 8409 := Classical.byContradiction fun opp => cl16400 u132 opp
  have u135 : ¬ P 2800 := fun opp => cl16397 u134 opp
  have u136 : P 2697 := Classical.byContradiction fun opp => cl25692 u78 opp u135 arg5 u116
  have u137 : P 2581 := Classical.byContradiction fun opp => cl25583 u78 opp u135 u125 arg5
  have u138 : ¬ P 8012 := fun opp => cl13692 opp u136
  have u139 : ¬ P 8026 := fun opp => cl13782 opp u137
  have u140 : ¬ P 8013 := fun opp => cl13694 opp u138
  have u141 : ¬ P 8027 := fun opp => cl13784 opp u139
  exact cl13846 u60 u59 u53 u56 u58 u57 u54 u55 u52 u140 u88 u51 u50 u129 u97 u49 u48 u141 u133 u47 u46

theorem rup26818 (P : Nat → Prop)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl25248 : C25248 P)
    (cl25247 : C25247 P)
    (cl25303 : C25303 P)
    (cl25302 : C25302 P)
    (cl25256 : C25256 P)
    (cl25255 : C25255 P)
    (cl25690 : C25690 P)
    (cl25659 : C25659 P)
    (cl25656 : C25656 P)
    (cl25655 : C25655 P)
    (cl25447 : C25447 P)
    (cl25395 : C25395 P)
    (cl24916 : C24916 P)
    (cl25393 : C25393 P)
    (cl18677 : C18677 P)
    (cl25283 : C25283 P)
    (cl25412 : C25412 P)
    (cl25398 : C25398 P)
    (cl25522 : C25522 P)
    (cl25252 : C25252 P)
    (cl25251 : C25251 P)
    (cl25619 : C25619 P)
    (cl25618 : C25618 P)
    (cl25581 : C25581 P)
    (cl25329 : C25329 P)
    (cl25311 : C25311 P)
    (cl25271 : C25271 P)
    (cl24909 : C24909 P)
    (cl24912 : C24912 P)
    (cl18679 : C18679 P)
    (cl18686 : C18686 P)
    (cl24978 : C24978 P)
    (cl24990 : C24990 P)
    (cl25179 : C25179 P)
    (cl25178 : C25178 P)
    (cl25087 : C25087 P)
    (cl25086 : C25086 P)
    (cl25682 : C25682 P)
    (cl25608 : C25608 P)
    (cl25606 : C25606 P)
    (cl25604 : C25604 P)
    (cl25572 : C25572 P)
    (cl25516 : C25516 P)
    (cl24922 : C24922 P)
    (cl25518 : C25518 P)
    (cl18674 : C18674 P)
    (cl25153 : C25153 P)
    (cl25351 : C25351 P)
    (cl25338 : C25338 P)
    (cl25494 : C25494 P)
    (cl25067 : C25067 P)
    (cl25066 : C25066 P)
    (cl25529 : C25529 P)
    (cl25458 : C25458 P)
    (cl24964 : C24964 P)
    (cl25361 : C25361 P)
    (cl25289 : C25289 P)
    (cl25017 : C25017 P)
    (cl24910 : C24910 P)
    (cl24948 : C24948 P)
    (cl18684 : C18684 P)
    (cl26807 : C26807 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl24935 : C24935 P)
    (cl14442 : C14442 P)
    (cl14444 : C14444 P)
    (cl26806 : C26806 P)
    (cl25138 : C25138 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16439 : C16439 P)
    (cl16442 : C16442 P)
    (cl26799 : C26799 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl24860 : C24860 P)
    (cl18695 : C18695 P)
    (cl16081 : C16081 P)
    (cl25134 : C25134 P)
    (cl16036 : C16036 P)
    (cl24959 : C24959 P)
    (cl14986 : C14986 P)
    (cl15031 : C15031 P)
    (cl26810 : C26810 P)
    (cl16463 : C16463 P)
    (cl16466 : C16466 P)
    (cl16504 : C16504 P)
    (cl16478 : C16478 P)
    (cl16475 : C16475 P)
    (cl16476 : C16476 P)
    (cl24853 : C24853 P)
    (cl16410 : C16410 P)
    (cl18704 : C18704 P)
    (cl16412 : C16412 P)
    (cl25194 : C25194 P)
    (cl25263 : C25263 P)
    (cl14520 : C14520 P)
    (cl24913 : C24913 P)
    (cl24960 : C24960 P)
    (cl25272 : C25272 P)
    (cl25391 : C25391 P)
    (cl14475 : C14475 P)
    (cl14522 : C14522 P)
    (cl13536 : C13536 P)
    (cl14430 : C14430 P)
    (cl13491 : C13491 P)
    (cl13446 : C13446 P)
    (cl14477 : C14477 P)
    (cl13538 : C13538 P)
    (cl14432 : C14432 P)
    (cl13493 : C13493 P)
    (cl13448 : C13448 P)
    (cl13600 : C13600 P)
    (cl13460 : C13460 P)
    (cl13458 : C13458 P)
    (cl24887 : C24887 P)
    (cl13703 : C13703 P)
    (cl13706 : C13706 P)
    (cl26811 : C26811 P)
    (cl14532 : C14532 P)
    (cl18719 : C18719 P)
    (cl14534 : C14534 P)
    (cl14934 : C14934 P)
    (cl14584 : C14584 P)
    (cl14936 : C14936 P)
    (cl14489 : C14489 P)
    (cl14486 : C14486 P)
    (cl18762 : C18762 P)
    (cl15984 : C15984 P)
    (cl15986 : C15986 P)
    (cl26812 : C26812 P)
    (cl14721 : C14721 P)
    (cl24875 : C24875 P)
    (cl14723 : C14723 P)
    (cl14676 : C14676 P)
    (cl14678 : C14678 P)
    (cl26813 : C26813 P)
    (cl14922 : C14922 P)
    (cl14924 : C14924 P)
    (cl26817 : C26817 P)
    (cl14969 : C14969 P)
    (cl15076 : C15076 P)
    (cl15014 : C15014 P)
    (cl15011 : C15011 P)
    (cl25334 : C25334 P)
    (cl25582 : C25582 P)
    (cl26816 : C26816 P)
    (cl13782 : C13782 P)
    (cl24848 : C24848 P)
    (cl26785 : C26785 P)
    (cl16438 : C16438 P)
    (cl13784 : C13784 P)
    (cl13737 : C13737 P)
    (cl13801 : C13801 P)
    (cl16400 : C16400 P)
    (cl13739 : C13739 P)
    (cl16397 : C16397 P)
    (cl13846 : C13846 P)
    (cl13694 : C13694 P)
    (cl13692 : C13692 P)
    (cl25691 : C25691 P)
    (cl25692 : C25692 P)
    (cl16016 : C16016 P)
    (cl24841 : C24841 P)
    (cl15971 : C15971 P)
    (cl16019 : C16019 P)
    (cl16061 : C16061 P)
    (cl15974 : C15974 P)
    (cl16064 : C16064 P)
    (cl16126 : C16126 P)
    : C26818 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : ¬ P 8425 := fun opp => cl26757 opp
  have u1 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u2 : ¬ P 7996 := fun opp => cl24997 opp
  have u3 : ¬ P 7995 := fun opp => cl24996 opp
  have u4 : ¬ P 7989 := fun opp => cl25083 opp
  have u5 : ¬ P 7988 := fun opp => cl25082 opp
  have u6 : ¬ P 7982 := fun opp => cl25005 opp
  have u7 : ¬ P 7981 := fun opp => cl25004 opp
  have u8 : ¬ P 7975 := fun opp => cl25728 opp
  have u9 : ¬ P 7965 := fun opp => cl25687 opp
  have u10 : ¬ P 7972 := fun opp => cl25685 opp
  have u11 : ¬ P 7974 := fun opp => cl25646 opp
  have u12 : ¬ P 7963 := fun opp => cl25652 opp
  have u13 : ¬ P 7970 := fun opp => cl25648 opp
  have u14 : ¬ P 7968 := fun opp => cl24971 opp
  have u15 : ¬ P 7967 := fun opp => cl25650 opp
  have u16 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u17 : ¬ P 8140 := fun opp => cl25248 opp
  have u18 : ¬ P 8139 := fun opp => cl25247 opp
  have u19 : ¬ P 8133 := fun opp => cl25303 opp
  have u20 : ¬ P 8132 := fun opp => cl25302 opp
  have u21 : ¬ P 8126 := fun opp => cl25256 opp
  have u22 : ¬ P 8125 := fun opp => cl25255 opp
  have u23 : ¬ P 8116 := fun opp => cl25690 opp
  have u24 : ¬ P 8114 := fun opp => cl25659 opp
  have u25 : ¬ P 8119 := fun opp => cl25656 opp
  have u26 : ¬ P 8118 := fun opp => cl25655 opp
  have u27 : ¬ P 8109 := fun opp => cl25447 opp
  have u28 : ¬ P 8107 := fun opp => cl25395 opp
  have u29 : ¬ P 8112 := fun opp => cl24916 opp
  have u30 : ¬ P 8111 := fun opp => cl25393 opp
  have u31 : P 8141 := Classical.byContradiction fun opp => cl18677 opp
  have u32 : ¬ P 8212 := fun opp => cl25283 opp
  have u33 : ¬ P 8211 := fun opp => cl25412 opp
  have u34 : ¬ P 8205 := fun opp => cl25398 opp
  have u35 : ¬ P 8204 := fun opp => cl25522 opp
  have u36 : ¬ P 8198 := fun opp => cl25252 opp
  have u37 : ¬ P 8197 := fun opp => cl25251 opp
  have u38 : ¬ P 8191 := fun opp => cl25619 opp
  have u39 : ¬ P 8190 := fun opp => cl25618 opp
  have u40 : ¬ P 8188 := fun opp => cl25581 opp
  have u41 : ¬ P 8183 := fun opp => cl25329 opp
  have u42 : ¬ P 8186 := fun opp => cl25311 opp
  have u43 : ¬ P 8181 := fun opp => cl25271 opp
  have u44 : ¬ P 8184 := fun opp => cl24909 opp
  have u45 : ¬ P 8179 := fun opp => cl24912 opp
  have u46 : P 8213 := Classical.byContradiction fun opp => cl18679 opp
  have u47 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u48 : ¬ P 8032 := fun opp => cl24978 opp
  have u49 : ¬ P 8031 := fun opp => cl24990 opp
  have u50 : ¬ P 8025 := fun opp => cl25179 opp
  have u51 : ¬ P 8024 := fun opp => cl25178 opp
  have u52 : ¬ P 8018 := fun opp => cl25087 opp
  have u53 : ¬ P 8017 := fun opp => cl25086 opp
  have u54 : ¬ P 8011 := fun opp => cl25682 opp
  have u55 : ¬ P 8001 := fun opp => cl25608 opp
  have u56 : ¬ P 8008 := fun opp => cl25606 opp
  have u57 : ¬ P 8010 := fun opp => cl25604 opp
  have u58 : ¬ P 8003 := fun opp => cl25572 opp
  have u59 : ¬ P 8006 := fun opp => cl25516 opp
  have u60 : ¬ P 8004 := fun opp => cl24922 opp
  have u61 : ¬ P 7999 := fun opp => cl25518 opp
  have u62 : P 8033 := Classical.byContradiction fun opp => cl18674 opp
  have u63 : ¬ P 8367 := fun opp => cl25153 opp
  have u64 : ¬ P 8366 := fun opp => cl25351 opp
  have u65 : ¬ P 8360 := fun opp => cl25338 opp
  have u66 : ¬ P 8359 := fun opp => cl25494 opp
  have u67 : ¬ P 8353 := fun opp => cl25067 opp
  have u68 : ¬ P 8352 := fun opp => cl25066 opp
  have u69 : ¬ P 8345 := fun opp => cl25529 opp
  have u70 : ¬ P 8343 := fun opp => cl25458 opp
  have u71 : ¬ P 8346 := fun opp => cl24964 opp
  have u72 : ¬ P 8338 := fun opp => cl25361 opp
  have u73 : ¬ P 8336 := fun opp => cl25289 opp
  have u74 : ¬ P 8341 := fun opp => cl25017 opp
  have u75 : ¬ P 8339 := fun opp => cl24910 opp
  have u76 : ¬ P 8334 := fun opp => cl24948 opp
  have u77 : P 8368 := Classical.byContradiction fun opp => cl18684 opp
  have u78 : P 2926 := Classical.byContradiction fun opp => cl26807 opp arg1 arg3
  have u79 : ¬ P 8407 := fun opp => cl16385 opp u78
  have u80 : ¬ P 8408 := fun opp => cl16388 opp u79
  have u81 : P 3049 := Classical.byContradiction fun opp => cl24935 arg1 opp
  have u82 : ¬ P 8122 := fun opp => cl14442 opp u81
  have u83 : ¬ P 8123 := fun opp => cl14444 opp u82
  have u84 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg3
  have u85 : P 3358 := Classical.byContradiction fun opp => cl25138 u84 opp
  have u86 : ¬ P 8418 := fun opp => cl16451 opp u85
  have u87 : ¬ P 8419 := fun opp => cl16454 opp u86
  have u88 : ¬ P 8416 := fun opp => cl16439 opp u84
  have u89 : ¬ P 8417 := fun opp => cl16442 opp u88
  have u90 : ¬ P 7993 := fun opp => cl26799 opp arg3
  have u91 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg3
  have u92 : ¬ P 8021 := fun opp => cl13748 opp u91
  have u93 : ¬ P 8022 := fun opp => cl13751 opp u92
  have u94 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg3
  have u95 : ¬ P 7985 := fun opp => cl13502 opp u94
  have u96 : ¬ P 7986 := fun opp => cl13505 opp u95
  have u97 : P 3432 := Classical.byContradiction fun opp => cl24860 arg3 opp
  have u98 : ¬ P 3433 := fun opp => cl18695 opp u97
  have u99 : ¬ P 8364 := fun opp => cl16081 opp u98
  have u100 : ¬ P 3529 := fun opp => cl25134 opp arg3
  have u101 : ¬ P 8357 := fun opp => cl16036 opp u100
  have u102 : ¬ P 3225 := fun opp => cl24959 opp arg3
  have u103 : ¬ P 8202 := fun opp => cl14986 opp u102
  have u104 : ¬ P 8209 := fun opp => cl15031 opp arg3
  have u105 : P 3280 := Classical.byContradiction fun opp => cl26810 opp arg0 arg1 arg2 arg3
  have u106 : ¬ P 8420 := fun opp => cl16463 opp u105
  have u107 : ¬ P 8421 := fun opp => cl16466 opp u106
  have u108 : P 8423 := Classical.byContradiction fun opp => cl16504 u1 u89 u87 u107 opp u0
  have u109 : P 8422 := Classical.byContradiction fun opp => cl16478 u108 opp
  have u110 : ¬ P 3170 := fun opp => cl16475 u109 opp
  have u111 : ¬ P 3171 := fun opp => cl16476 u109 opp
  have u112 : P 2643 := Classical.byContradiction fun opp => cl24853 opp u110
  have u113 : ¬ P 8411 := fun opp => cl16410 opp u112
  have u114 : ¬ P 2642 := fun opp => cl18704 u112 opp
  have u115 : ¬ P 8412 := fun opp => cl16412 opp u113
  have u116 : P 3097 := Classical.byContradiction fun opp => cl25194 u114 opp
  have u117 : P 3065 := Classical.byContradiction fun opp => cl25263 u114 opp
  have u118 : ¬ P 8134 := fun opp => cl14520 opp u116
  have u119 : P 2569 := Classical.byContradiction fun opp => cl24913 u116 opp
  have u120 : P 3033 := Classical.byContradiction fun opp => cl24960 u116 opp
  have u121 : P 2537 := Classical.byContradiction fun opp => cl25272 u116 opp
  have u122 : P 2505 := Classical.byContradiction fun opp => cl25391 u116 opp
  have u123 : ¬ P 8127 := fun opp => cl14475 opp u117
  have u124 : ¬ P 8135 := fun opp => cl14522 opp u118
  have u125 : ¬ P 7990 := fun opp => cl13536 opp u119
  have u126 : ¬ P 8120 := fun opp => cl14430 opp u120
  have u127 : ¬ P 7983 := fun opp => cl13491 opp u121
  have u128 : ¬ P 7976 := fun opp => cl13446 opp u122
  have u129 : ¬ P 8128 := fun opp => cl14477 opp u123
  have u130 : ¬ P 7991 := fun opp => cl13538 opp u125
  have u131 : ¬ P 8121 := fun opp => cl14432 opp u126
  have u132 : ¬ P 7984 := fun opp => cl13493 opp u127
  have u133 : ¬ P 7977 := fun opp => cl13448 opp u128
  have u134 : P 7979 := Classical.byContradiction fun opp => cl13600 u16 u12 u9 u15 u14 u13 u10 u11 u8 u133 opp u7 u6 u132 u96 u5 u4 u130 u90 u3 u2
  have u135 : P 7978 := Classical.byContradiction fun opp => cl13460 u134 opp
  have u136 : ¬ P 2521 := fun opp => cl13458 u135 opp
  have u137 : P 2712 := Classical.byContradiction fun opp => cl24887 u136 opp
  have u138 : ¬ P 8014 := fun opp => cl13703 opp u137
  have u139 : ¬ P 8015 := fun opp => cl13706 opp u138
  have u140 : P 3113 := Classical.byContradiction fun opp => cl26811 opp u109 u80 arg2 arg3
  have u141 : ¬ P 8136 := fun opp => cl14532 opp u140
  have u142 : P 3305 := Classical.byContradiction fun opp => cl18719 u84 u140 opp
  have u143 : ¬ P 8137 := fun opp => cl14534 opp u141
  have u144 : ¬ P 8194 := fun opp => cl14934 opp u142
  have u145 : P 8130 := Classical.byContradiction fun opp => cl14584 u31 u28 u27 u30 u29 u24 u23 u26 u25 u131 u83 u22 u21 u129 opp u20 u19 u124 u143 u18 u17
  have u146 : ¬ P 8195 := fun opp => cl14936 opp u144
  have u147 : P 8129 := Classical.byContradiction fun opp => cl14489 u145 opp
  have u148 : ¬ P 3080 := fun opp => cl14486 u147 opp
  have u149 : P 3561 := Classical.byContradiction fun opp => cl18762 u84 u136 u148 opp
  have u150 : ¬ P 8349 := fun opp => cl15984 opp u149
  have u151 : ¬ P 8350 := fun opp => cl15986 opp u150
  have u152 : P 3209 := Classical.byContradiction fun opp => cl26812 opp u151 u146 u136 arg3
  have u153 : ¬ P 8163 := fun opp => cl14721 opp u152
  have u154 : P 3177 := Classical.byContradiction fun opp => cl24875 u152 opp
  have u155 : ¬ P 8164 := fun opp => cl14723 opp u153
  have u156 : ¬ P 8156 := fun opp => cl14676 opp u154
  have u157 : ¬ P 8157 := fun opp => cl14678 opp u156
  have u158 : P 3289 := Classical.byContradiction fun opp => cl26813 opp u151 arg3
  have u159 : ¬ P 8192 := fun opp => cl14922 opp u158
  have u160 : ¬ P 8193 := fun opp => cl14924 opp u159
  have u161 : ¬ P 8199 := fun opp => cl26817 opp u157 u155 u148 u112 u111 arg0 u78 arg2 arg3
  have u162 : ¬ P 8200 := fun opp => cl14969 opp u161
  have u163 : P 8207 := Classical.byContradiction fun opp => cl15076 u46 u45 u43 u41 u44 u42 u40 u39 u38 u160 u146 u37 u36 u162 u103 u35 u34 opp u104 u33 u32
  have u164 : P 8206 := Classical.byContradiction fun opp => cl15014 u163 opp
  have u165 : ¬ P 3076 := fun opp => cl15011 u164 opp
  have u166 : ¬ P 3108 := fun opp => cl25334 opp u136 u165
  have u167 : P 2581 := Classical.byContradiction fun opp => cl25582 u136 opp u165
  have u168 : ¬ P 8406 := fun opp => cl26816 opp u166 u148 u136 u111 arg0 arg3
  have u169 : ¬ P 8026 := fun opp => cl13782 opp u167
  have u170 : P 2729 := Classical.byContradiction fun opp => cl24848 u167 opp
  have u171 : ¬ P 2595 := fun opp => cl26785 u89 u78 u168 arg2 opp arg3
  have u172 : P 8410 := Classical.byContradiction fun opp => cl16438 u47 u168 u80 opp u115 arg2
  have u173 : ¬ P 8027 := fun opp => cl13784 opp u169
  have u174 : ¬ P 8019 := fun opp => cl13737 opp u170
  have u175 : ¬ P 8029 := fun opp => cl13801 opp u171
  have u176 : P 8409 := Classical.byContradiction fun opp => cl16400 u172 opp
  have u177 : ¬ P 8020 := fun opp => cl13739 opp u174
  have u178 : ¬ P 2800 := fun opp => cl16397 u176 opp
  have u179 : P 8013 := Classical.byContradiction fun opp => cl13846 u62 u61 u55 u58 u60 u59 u56 u57 u54 opp u139 u53 u52 u177 u93 u51 u50 u173 u175 u49 u48
  have u180 : P 8012 := Classical.byContradiction fun opp => cl13694 u179 opp
  have u181 : ¬ P 2697 := fun opp => cl13692 u180 opp
  have u182 : P 3522 := Classical.byContradiction fun opp => cl25691 u136 u181 opp
  have u183 : P 3544 := Classical.byContradiction fun opp => cl25692 u136 u181 u178 u111 opp
  have u184 : ¬ P 8354 := fun opp => cl16016 opp u182
  have u185 : P 3428 := Classical.byContradiction fun opp => cl24841 u182 opp
  have u186 : ¬ P 8347 := fun opp => cl15971 opp u183
  have u187 : ¬ P 8355 := fun opp => cl16019 opp u184
  have u188 : ¬ P 8361 := fun opp => cl16061 opp u185
  have u189 : ¬ P 8348 := fun opp => cl15974 opp u186
  have u190 : ¬ P 8362 := fun opp => cl16064 opp u188
  exact cl16126 u77 u76 u73 u72 u75 u74 u70 u69 u71 u189 u151 u68 u67 u187 u101 u66 u65 u190 u99 u64 u63

theorem rup26819 (P : Nat → Prop)
    (cl18686 : C18686 P)
    (cl26818 : C26818 P)
    (cl16379 : C16379 P)
    (cl15329 : C15329 P)
    (cl26807 : C26807 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl26806 : C26806 P)
    (cl26779 : C26779 P)
    (cl15360 : C15360 P)
    (cl15362 : C15362 P)
    (cl16475 : C16475 P)
    (cl16476 : C16476 P)
    (cl24853 : C24853 P)
    (cl25286 : C25286 P)
    (cl16410 : C16410 P)
    (cl16412 : C16412 P)
    (cl26774 : C26774 P)
    (cl16438 : C16438 P)
    (cl18728 : C18728 P)
    (cl16400 : C16400 P)
    (cl16397 : C16397 P)
    : C26819 P := by
  intro arg0 arg1 arg2 arg3 arg4
  have u0 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u1 : ¬ P 3374 := fun opp => cl26818 opp arg2 arg3 arg4
  have u2 : ¬ P 8406 := fun opp => cl16379 opp u1
  have u3 : ¬ P 8251 := fun opp => cl15329 opp u1
  have u4 : P 2926 := Classical.byContradiction fun opp => cl26807 opp arg2 arg4
  have u5 : ¬ P 8407 := fun opp => cl16385 opp u4
  have u6 : ¬ P 8408 := fun opp => cl16388 opp u5
  have u7 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg4
  have u8 : P 2691 := Classical.byContradiction fun opp => cl26779 opp u7
  have u9 : ¬ P 8256 := fun opp => cl15360 opp u8
  have u10 : ¬ P 8257 := fun opp => cl15362 opp u9
  have u11 : ¬ P 3170 := fun opp => cl16475 arg0 opp
  have u12 : ¬ P 3171 := fun opp => cl16476 arg0 opp
  have u13 : P 2643 := Classical.byContradiction fun opp => cl24853 opp u11
  have u14 : P 2974 := Classical.byContradiction fun opp => cl25286 opp arg4 u12
  have u15 : ¬ P 8411 := fun opp => cl16410 opp u13
  have u16 : ¬ P 8412 := fun opp => cl16412 opp u15
  have u17 : ¬ P 2596 := fun opp => cl26774 arg1 u2 u3 u10 u16 arg3 opp
  have u18 : P 8410 := Classical.byContradiction fun opp => cl16438 u0 u2 u6 opp u16 arg3
  have u19 : P 2800 := Classical.byContradiction fun opp => cl18728 u14 u17 opp
  have u20 : P 8409 := Classical.byContradiction fun opp => cl16400 u18 opp
  exact cl16397 u20 u19

theorem rup26820 (P : Nat → Prop)
    (cl18686 : C18686 P)
    (cl24856 : C24856 P)
    (cl25160 : C25160 P)
    (cl16398 : C16398 P)
    (cl16410 : C16410 P)
    (cl16400 : C16400 P)
    (cl16412 : C16412 P)
    (cl16438 : C16438 P)
    : C26820 P := by
  intro arg0 arg1 arg2 arg3
  have u0 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u1 : P 2801 := Classical.byContradiction fun opp => cl24856 opp arg0
  have u2 : P 2643 := Classical.byContradiction fun opp => cl25160 opp arg0
  have u3 : ¬ P 8409 := fun opp => cl16398 opp u1
  have u4 : ¬ P 8411 := fun opp => cl16410 opp u2
  have u5 : ¬ P 8410 := fun opp => cl16400 opp u3
  have u6 : ¬ P 8412 := fun opp => cl16412 opp u4
  exact cl16438 u0 arg1 arg2 u5 u6 arg3

theorem rup26821 (P : Nat → Prop)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl18686 : C18686 P)
    (cl26806 : C26806 P)
    (cl25138 : C25138 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16439 : C16439 P)
    (cl16442 : C16442 P)
    (cl25122 : C25122 P)
    (cl13748 : C13748 P)
    (cl13751 : C13751 P)
    (cl26807 : C26807 P)
    (cl16385 : C16385 P)
    (cl16388 : C16388 P)
    (cl26818 : C26818 P)
    (cl16379 : C16379 P)
    (cl26785 : C26785 P)
    (cl13801 : C13801 P)
    (cl26820 : C26820 P)
    (cl16463 : C16463 P)
    (cl16466 : C16466 P)
    (cl16504 : C16504 P)
    (cl16478 : C16478 P)
    (cl16475 : C16475 P)
    (cl16476 : C16476 P)
    (cl26811 : C26811 P)
    (cl26819 : C26819 P)
    (cl24853 : C24853 P)
    (cl14532 : C14532 P)
    (cl15374 : C15374 P)
    (cl16410 : C16410 P)
    (cl14534 : C14534 P)
    (cl15371 : C15371 P)
    (cl16412 : C16412 P)
    (cl26794 : C26794 P)
    (cl16438 : C16438 P)
    (cl13706 : C13706 P)
    (cl16400 : C16400 P)
    (cl13703 : C13703 P)
    (cl16397 : C16397 P)
    (cl24887 : C24887 P)
    (cl25155 : C25155 P)
    (cl13458 : C13458 P)
    (cl26760 : C26760 P)
    : C26821 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 8425 := fun opp => cl26757 opp
  have u1 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u2 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u3 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg2
  have u4 : P 3358 := Classical.byContradiction fun opp => cl25138 u3 opp
  have u5 : ¬ P 8418 := fun opp => cl16451 opp u4
  have u6 : ¬ P 8419 := fun opp => cl16454 opp u5
  have u7 : ¬ P 8416 := fun opp => cl16439 opp u3
  have u8 : ¬ P 8417 := fun opp => cl16442 opp u7
  have u9 : P 2744 := Classical.byContradiction fun opp => cl25122 opp arg2
  have u10 : ¬ P 8021 := fun opp => cl13748 opp u9
  have u11 : ¬ P 8022 := fun opp => cl13751 opp u10
  have u12 : P 2926 := Classical.byContradiction fun opp => cl26807 opp arg0 arg2
  have u13 : ¬ P 8407 := fun opp => cl16385 opp u12
  have u14 : ¬ P 8408 := fun opp => cl16388 opp u13
  have u15 : ¬ P 3374 := fun opp => cl26818 opp arg0 arg1 arg2
  have u16 : ¬ P 8406 := fun opp => cl16379 opp u15
  have u17 : ¬ P 2595 := fun opp => cl26785 u8 u12 u16 arg1 opp arg2
  have u18 : ¬ P 8029 := fun opp => cl13801 opp u17
  have u19 : P 3280 := Classical.byContradiction fun opp => cl26820 opp u16 u14 arg1
  have u20 : ¬ P 8420 := fun opp => cl16463 opp u19
  have u21 : ¬ P 8421 := fun opp => cl16466 opp u20
  have u22 : P 8423 := Classical.byContradiction fun opp => cl16504 u1 u8 u6 u21 opp u0
  have u23 : P 8422 := Classical.byContradiction fun opp => cl16478 u22 opp
  have u24 : ¬ P 3170 := fun opp => cl16475 u23 opp
  have u25 : ¬ P 3171 := fun opp => cl16476 u23 opp
  have u26 : P 3113 := Classical.byContradiction fun opp => cl26811 opp u23 u14 arg1 arg2
  have u27 : P 8259 := Classical.byContradiction fun opp => cl26819 u23 opp arg0 arg1 arg2
  have u28 : P 2643 := Classical.byContradiction fun opp => cl24853 opp u24
  have u29 : ¬ P 8136 := fun opp => cl14532 opp u26
  have u30 : P 8258 := Classical.byContradiction fun opp => cl15374 u27 opp
  have u31 : ¬ P 8411 := fun opp => cl16410 opp u28
  have u32 : ¬ P 8137 := fun opp => cl14534 opp u29
  have u33 : ¬ P 2500 := fun opp => cl15371 u30 opp
  have u34 : ¬ P 8412 := fun opp => cl16412 opp u31
  have u35 : P 8015 := Classical.byContradiction fun opp => cl26794 u33 opp u18 u11
  have u36 : P 8410 := Classical.byContradiction fun opp => cl16438 u2 u16 u14 opp u34 arg1
  have u37 : P 8014 := Classical.byContradiction fun opp => cl13706 u35 opp
  have u38 : P 8409 := Classical.byContradiction fun opp => cl16400 u36 opp
  have u39 : ¬ P 2712 := fun opp => cl13703 u37 opp
  have u40 : ¬ P 2800 := fun opp => cl16397 u38 opp
  have u41 : P 2521 := Classical.byContradiction fun opp => cl24887 opp u39
  have u42 : P 3401 := Classical.byContradiction fun opp => cl25155 u40 u25 opp
  have u43 : ¬ P 7978 := fun opp => cl13458 opp u41
  exact cl26760 u24 u42 u43 u32 arg2

theorem rup26822 (P : Nat → Prop)
    (cl24997 : C24997 P)
    (cl24996 : C24996 P)
    (cl25083 : C25083 P)
    (cl25082 : C25082 P)
    (cl25005 : C25005 P)
    (cl25004 : C25004 P)
    (cl25728 : C25728 P)
    (cl25687 : C25687 P)
    (cl25685 : C25685 P)
    (cl25646 : C25646 P)
    (cl25652 : C25652 P)
    (cl25648 : C25648 P)
    (cl24971 : C24971 P)
    (cl25650 : C25650 P)
    (cl18673 : C18673 P)
    (cl26799 : C26799 P)
    (cl24931 : C24931 P)
    (cl13502 : C13502 P)
    (cl13505 : C13505 P)
    (cl24913 : C24913 P)
    (cl25272 : C25272 P)
    (cl25391 : C25391 P)
    (cl13536 : C13536 P)
    (cl13491 : C13491 P)
    (cl13446 : C13446 P)
    (cl13538 : C13538 P)
    (cl13493 : C13493 P)
    (cl13448 : C13448 P)
    (cl13600 : C13600 P)
    : C26822 P := by
  intro arg0 arg1 arg2
  have u0 : ¬ P 7996 := fun opp => cl24997 opp
  have u1 : ¬ P 7995 := fun opp => cl24996 opp
  have u2 : ¬ P 7989 := fun opp => cl25083 opp
  have u3 : ¬ P 7988 := fun opp => cl25082 opp
  have u4 : ¬ P 7982 := fun opp => cl25005 opp
  have u5 : ¬ P 7981 := fun opp => cl25004 opp
  have u6 : ¬ P 7975 := fun opp => cl25728 opp
  have u7 : ¬ P 7965 := fun opp => cl25687 opp
  have u8 : ¬ P 7972 := fun opp => cl25685 opp
  have u9 : ¬ P 7974 := fun opp => cl25646 opp
  have u10 : ¬ P 7963 := fun opp => cl25652 opp
  have u11 : ¬ P 7970 := fun opp => cl25648 opp
  have u12 : ¬ P 7968 := fun opp => cl24971 opp
  have u13 : ¬ P 7967 := fun opp => cl25650 opp
  have u14 : P 7997 := Classical.byContradiction fun opp => cl18673 opp
  have u15 : ¬ P 7993 := fun opp => cl26799 opp arg2
  have u16 : P 2552 := Classical.byContradiction fun opp => cl24931 opp arg2
  have u17 : ¬ P 7985 := fun opp => cl13502 opp u16
  have u18 : ¬ P 7986 := fun opp => cl13505 opp u17
  have u19 : P 2569 := Classical.byContradiction fun opp => cl24913 arg0 opp
  have u20 : P 2537 := Classical.byContradiction fun opp => cl25272 arg0 opp
  have u21 : P 2505 := Classical.byContradiction fun opp => cl25391 arg0 opp
  have u22 : ¬ P 7990 := fun opp => cl13536 opp u19
  have u23 : ¬ P 7983 := fun opp => cl13491 opp u20
  have u24 : ¬ P 7976 := fun opp => cl13446 opp u21
  have u25 : ¬ P 7991 := fun opp => cl13538 opp u22
  have u26 : ¬ P 7984 := fun opp => cl13493 opp u23
  have u27 : ¬ P 7977 := fun opp => cl13448 opp u24
  exact cl13600 u14 u10 u7 u13 u12 u11 u8 u9 u6 u27 arg1 u5 u4 u26 u18 u3 u2 u25 u15 u1 u0

theorem rup26823 (P : Nat → Prop)
    (cl26757 : C26757 P)
    (cl18687 : C18687 P)
    (cl25138 : C25138 P)
    (cl16451 : C16451 P)
    (cl16454 : C16454 P)
    (cl16439 : C16439 P)
    (cl16442 : C16442 P)
    (cl25194 : C25194 P)
    (cl25421 : C25421 P)
    (cl18704 : C18704 P)
    (cl24881 : C24881 P)
    (cl24853 : C24853 P)
    (cl16463 : C16463 P)
    (cl16475 : C16475 P)
    (cl16466 : C16466 P)
    (cl16478 : C16478 P)
    (cl16504 : C16504 P)
    : C26823 P := by
  intro arg0 arg1
  have u0 : ¬ P 8425 := fun opp => cl26757 opp
  have u1 : P 8426 := Classical.byContradiction fun opp => cl18687 opp
  have u2 : P 3358 := Classical.byContradiction fun opp => cl25138 arg1 opp
  have u3 : ¬ P 8418 := fun opp => cl16451 opp u2
  have u4 : ¬ P 8419 := fun opp => cl16454 opp u3
  have u5 : ¬ P 8416 := fun opp => cl16439 opp arg1
  have u6 : ¬ P 8417 := fun opp => cl16442 opp u5
  have u7 : P 2642 := Classical.byContradiction fun opp => cl25194 opp arg0
  have u8 : P 2800 := Classical.byContradiction fun opp => cl25421 opp arg0
  have u9 : ¬ P 2643 := fun opp => cl18704 opp u7
  have u10 : P 3280 := Classical.byContradiction fun opp => cl24881 u8 opp
  have u11 : P 3170 := Classical.byContradiction fun opp => cl24853 u9 opp
  have u12 : ¬ P 8420 := fun opp => cl16463 opp u10
  have u13 : ¬ P 8422 := fun opp => cl16475 opp u11
  have u14 : ¬ P 8421 := fun opp => cl16466 opp u12
  have u15 : ¬ P 8423 := fun opp => cl16478 opp u13
  exact cl16504 u1 u6 u4 u14 u15 u0

theorem rup26824 (P : Nat → Prop)
    (cl26822 : C26822 P)
    (cl13460 : C13460 P)
    (cl13457 : C13457 P)
    (cl13458 : C13458 P)
    (cl26821 : C26821 P)
    (cl24887 : C24887 P)
    (cl16424 : C16424 P)
    (cl13703 : C13703 P)
    (cl16421 : C16421 P)
    (cl13706 : C13706 P)
    (cl24850 : C24850 P)
    (cl26804 : C26804 P)
    (cl26808 : C26808 P)
    (cl15740 : C15740 P)
    (cl14690 : C14690 P)
    (cl15737 : C15737 P)
    (cl14688 : C14688 P)
    (cl25009 : C25009 P)
    : C26824 P := by
  intro arg0 arg1
  have u0 : P 7979 := Classical.byContradiction fun opp => cl26822 arg0 opp arg1
  have u1 : P 7978 := Classical.byContradiction fun opp => cl13460 u0 opp
  have u2 : ¬ P 2520 := fun opp => cl13457 u1 opp
  have u3 : ¬ P 2521 := fun opp => cl13458 u1 opp
  have u4 : P 8414 := Classical.byContradiction fun opp => cl26821 u2 opp arg1
  have u5 : P 2712 := Classical.byContradiction fun opp => cl24887 u3 opp
  have u6 : P 8413 := Classical.byContradiction fun opp => cl16424 u4 opp
  have u7 : ¬ P 8014 := fun opp => cl13703 opp u5
  have u8 : ¬ P 2452 := fun opp => cl16421 u6 opp
  have u9 : ¬ P 8015 := fun opp => cl13706 opp u7
  have u10 : ¬ P 2500 := fun opp => cl24850 opp u8
  have u11 : P 8314 := Classical.byContradiction fun opp => cl26804 u8 opp arg1
  have u12 : P 8159 := Classical.byContradiction fun opp => cl26808 u10 opp u9 arg1
  have u13 : P 8313 := Classical.byContradiction fun opp => cl15740 u11 opp
  have u14 : P 8158 := Classical.byContradiction fun opp => cl14690 u12 opp
  have u15 : ¬ P 3496 := fun opp => cl15737 u13 opp
  have u16 : ¬ P 3193 := fun opp => cl14688 u14 opp
  exact cl25009 u16 u15

theorem rup26825 (P : Nat → Prop)
    (cl26806 : C26806 P)
    (cl26823 : C26823 P)
    (cl26824 : C26824 P)
    : C26825 P := by
  intro arg0
  have u0 : P 3372 := Classical.byContradiction fun opp => cl26806 opp arg0
  have u1 : P 3097 := Classical.byContradiction fun opp => cl26823 opp u0
  exact cl26824 u1 arg0

theorem rup26826 (P : Nat → Prop)
    (cl26825 : C26825 P)
    (cl14487 : C14487 P)
    : C26826 P := by
  intro arg0
  have u0 : P 3081 := Classical.byContradiction fun opp => cl26825 opp
  exact cl14487 arg0 u0

theorem rup26827 (P : Nat → Prop)
    (cl26825 : C26825 P)
    (cl24844 : C24844 P)
    : C26827 P := by
  intro arg0
  have u0 : P 3081 := Classical.byContradiction fun opp => cl26825 opp
  exact cl24844 u0 arg0

theorem rup26828 (P : Nat → Prop)
    (cl26825 : C26825 P)
    (cl24914 : C24914 P)
    : C26828 P := by
  intro arg0
  have u0 : P 3081 := Classical.byContradiction fun opp => cl26825 opp
  exact cl24914 u0 arg0

theorem rup26830 (P : Nat → Prop)
    (cl26826 : C26826 P)
    (cl14489 : C14489 P)
    : C26830 P := by
  intro arg0
  have u0 : ¬ P 8129 := fun opp => cl26826 opp
  exact cl14489 arg0 u0

theorem rup26831 (P : Nat → Prop)
    (cl26827 : C26827 P)
    (cl14532 : C14532 P)
    : C26831 P := by
  intro arg0
  have u0 : P 3113 := Classical.byContradiction fun opp => cl26827 opp
  exact cl14532 arg0 u0

theorem rup26833 (P : Nat → Prop)
    (cl26828 : C26828 P)
    (cl14442 : C14442 P)
    : C26833 P := by
  intro arg0
  have u0 : P 3049 := Classical.byContradiction fun opp => cl26828 opp
  exact cl14442 arg0 u0

theorem rup26835 (P : Nat → Prop)
    (cl26831 : C26831 P)
    (cl14534 : C14534 P)
    : C26835 P := by
  intro arg0
  have u0 : ¬ P 8136 := fun opp => cl26831 opp
  exact cl14534 arg0 u0

theorem rup26836 (P : Nat → Prop)
    (cl26833 : C26833 P)
    (cl14444 : C14444 P)
    : C26836 P := by
  intro arg0
  have u0 : ¬ P 8122 := fun opp => cl26833 opp
  exact cl14444 arg0 u0

theorem rup26837 (P : Nat → Prop)
    (cl25248 : C25248 P)
    (cl25247 : C25247 P)
    (cl26836 : C26836 P)
    (cl25303 : C25303 P)
    (cl25302 : C25302 P)
    (cl26835 : C26835 P)
    (cl26830 : C26830 P)
    (cl25256 : C25256 P)
    (cl25255 : C25255 P)
    (cl25690 : C25690 P)
    (cl25659 : C25659 P)
    (cl25656 : C25656 P)
    (cl25655 : C25655 P)
    (cl25447 : C25447 P)
    (cl25395 : C25395 P)
    (cl24916 : C24916 P)
    (cl25393 : C25393 P)
    (cl18677 : C18677 P)
    (cl14520 : C14520 P)
    (cl24879 : C24879 P)
    (cl24960 : C24960 P)
    (cl14522 : C14522 P)
    (cl14475 : C14475 P)
    (cl14430 : C14430 P)
    (cl14477 : C14477 P)
    (cl14432 : C14432 P)
    (cl14584 : C14584 P)
    : C26837 P := by
  intro arg0
  have u0 : ¬ P 8140 := fun opp => cl25248 opp
  have u1 : ¬ P 8139 := fun opp => cl25247 opp
  have u2 : ¬ P 8123 := fun opp => cl26836 opp
  have u3 : ¬ P 8133 := fun opp => cl25303 opp
  have u4 : ¬ P 8132 := fun opp => cl25302 opp
  have u5 : ¬ P 8137 := fun opp => cl26835 opp
  have u6 : ¬ P 8130 := fun opp => cl26830 opp
  have u7 : ¬ P 8126 := fun opp => cl25256 opp
  have u8 : ¬ P 8125 := fun opp => cl25255 opp
  have u9 : ¬ P 8116 := fun opp => cl25690 opp
  have u10 : ¬ P 8114 := fun opp => cl25659 opp
  have u11 : ¬ P 8119 := fun opp => cl25656 opp
  have u12 : ¬ P 8118 := fun opp => cl25655 opp
  have u13 : ¬ P 8109 := fun opp => cl25447 opp
  have u14 : ¬ P 8107 := fun opp => cl25395 opp
  have u15 : ¬ P 8112 := fun opp => cl24916 opp
  have u16 : ¬ P 8111 := fun opp => cl25393 opp
  have u17 : P 8141 := Classical.byContradiction fun opp => cl18677 opp
  have u18 : ¬ P 8134 := fun opp => cl14520 opp arg0
  have u19 : P 3065 := Classical.byContradiction fun opp => cl24879 arg0 opp
  have u20 : P 3033 := Classical.byContradiction fun opp => cl24960 arg0 opp
  have u21 : ¬ P 8135 := fun opp => cl14522 opp u18
  have u22 : ¬ P 8127 := fun opp => cl14475 opp u19
  have u23 : ¬ P 8120 := fun opp => cl14430 opp u20
  have u24 : ¬ P 8128 := fun opp => cl14477 opp u22
  have u25 : ¬ P 8121 := fun opp => cl14432 opp u23
  exact cl14584 u17 u14 u13 u16 u15 u10 u9 u12 u11 u25 u2 u8 u7 u24 u6 u4 u3 u21 u5 u1 u0

theorem rup26839 (P : Nat → Prop)
    (cl26837 : C26837 P)
    (cl25194 : C25194 P)
    : C26839 P := by
  intro arg0
  have u0 : ¬ P 3097 := fun opp => cl26837 opp
  exact cl25194 arg0 u0

theorem rup26840 (P : Nat → Prop)
    (cl26837 : C26837 P)
    (cl25375 : C25375 P)
    : C26840 P := by
  intro arg0
  have u0 : ¬ P 3097 := fun opp => cl26837 opp
  exact cl25375 arg0 u0

theorem rup26841 (P : Nat → Prop)
    (cl26837 : C26837 P)
    (cl25421 : C25421 P)
    : C26841 P := by
  intro arg0
  have u0 : ¬ P 3097 := fun opp => cl26837 opp
  exact cl25421 arg0 u0

theorem rup26842 (P : Nat → Prop)
    (cl26837 : C26837 P)
    (cl26823 : C26823 P)
    : C26842 P := by
  intro arg0
  have u0 : ¬ P 3097 := fun opp => cl26837 opp
  exact cl26823 u0 arg0

theorem rup26843 (P : Nat → Prop)
    (cl26839 : C26839 P)
    (cl16409 : C16409 P)
    : C26843 P := by
  intro arg0
  have u0 : P 2642 := Classical.byContradiction fun opp => cl26839 opp
  exact cl16409 arg0 u0

theorem rup26845 (P : Nat → Prop)
    (cl26840 : C26840 P)
    (cl16421 : C16421 P)
    : C26845 P := by
  intro arg0
  have u0 : P 2452 := Classical.byContradiction fun opp => cl26840 opp
  exact cl16421 arg0 u0

theorem rup26847 (P : Nat → Prop)
    (cl26841 : C26841 P)
    (cl16397 : C16397 P)
    : C26847 P := by
  intro arg0
  have u0 : P 2800 := Classical.byContradiction fun opp => cl26841 opp
  exact cl16397 arg0 u0

theorem rup26851 (P : Nat → Prop)
    (cl26841 : C26841 P)
    (cl24920 : C24920 P)
    : C26851 P := by
  intro arg0
  have u0 : P 2800 := Classical.byContradiction fun opp => cl26841 opp
  exact cl24920 u0 arg0

theorem rup26853 (P : Nat → Prop)
    (cl26842 : C26842 P)
    (cl16378 : C16378 P)
    : C26853 P := by
  intro arg0
  have u0 : ¬ P 3372 := fun opp => cl26842 opp
  exact cl16378 arg0 u0

theorem rup26854 (P : Nat → Prop)
    (cl26843 : C26843 P)
    (cl16412 : C16412 P)
    : C26854 P := by
  intro arg0
  have u0 : ¬ P 8411 := fun opp => cl26843 opp
  exact cl16412 arg0 u0

theorem rup26856 (P : Nat → Prop)
    (cl26845 : C26845 P)
    (cl16424 : C16424 P)
    : C26856 P := by
  intro arg0
  have u0 : ¬ P 8413 := fun opp => cl26845 opp
  exact cl16424 arg0 u0

theorem rup26857 (P : Nat → Prop)
    (cl26847 : C26847 P)
    (cl16400 : C16400 P)
    : C26857 P := by
  intro arg0
  have u0 : ¬ P 8409 := fun opp => cl26847 opp
  exact cl16400 arg0 u0

theorem rup26860 (P : Nat → Prop)
    (cl26851 : C26851 P)
    (cl16385 : C16385 P)
    : C26860 P := by
  intro arg0
  have u0 : P 2926 := Classical.byContradiction fun opp => cl26851 opp
  exact cl16385 arg0 u0

theorem rup26862 (P : Nat → Prop)
    (cl26854 : C26854 P)
    (cl18686 : C18686 P)
    (cl26856 : C26856 P)
    (cl26853 : C26853 P)
    (cl26857 : C26857 P)
    (cl16438 : C16438 P)
    : C26862 P := by
  intro arg0
  have u0 : ¬ P 8412 := fun opp => cl26854 opp
  have u1 : P 8415 := Classical.byContradiction fun opp => cl18686 opp
  have u2 : ¬ P 8414 := fun opp => cl26856 opp
  have u3 : ¬ P 8406 := fun opp => cl26853 opp
  have u4 : ¬ P 8410 := fun opp => cl26857 opp
  exact cl16438 u1 u3 arg0 u4 u0 u2

theorem rup26869 (P : Nat → Prop)
    (cl26862 : C26862 P)
    (cl26860 : C26860 P)
    (cl16388 : C16388 P)
    : C26869 P := by
  have u0 : P 8408 := Classical.byContradiction fun opp => cl26862 opp
  have u1 : ¬ P 8407 := fun opp => cl26860 opp
  exact cl16388 u0 u1

def Group0 (P : Nat → Prop) : Prop := C1795 P ∧ C1797 P ∧ C1800 P ∧ C1810 P ∧ C1812 P ∧ C1819 P ∧ C1821 P ∧ C4411 P ∧ C4413 P ∧ C4900 P ∧ C4902 P ∧ C4905 P ∧ C4915 P ∧ C4917 P ∧ C4924 P ∧ C4926 P ∧ C4929 P ∧ C4939 P ∧ C4941 P ∧ C6652 P ∧ C6656 P ∧ C7378 P ∧ C7380 P ∧ C7930 P

def Group1 (P : Nat → Prop) : Prop := C7934 P ∧ C8458 P ∧ C8460 P ∧ C8463 P ∧ C8470 P ∧ C8472 P ∧ C8500 P ∧ C8504 P ∧ C9424 P ∧ C9428 P ∧ C9550 P ∧ C9554 P ∧ C9559 P ∧ C9562 P ∧ C9566 P ∧ C10627 P ∧ C10631 P ∧ C10636 P ∧ C10639 P ∧ C10643 P ∧ C10753 P ∧ C10757 P ∧ C10762 P ∧ C10765 P

def Group2 (P : Nat → Prop) : Prop := C10769 P ∧ C11434 P ∧ C11438 P ∧ C11443 P ∧ C11446 P ∧ C11450 P ∧ C12640 P ∧ C12642 P ∧ C13158 P ∧ C13160 P ∧ C13173 P ∧ C13182 P ∧ C13184 P ∧ C13193 P ∧ C13196 P ∧ C13205 P ∧ C13208 P ∧ C13222 P ∧ C13359 P ∧ C13371 P ∧ C13383 P ∧ C13398 P ∧ C13405 P ∧ C13417 P

def Group3 (P : Nat → Prop) : Prop := C13429 P ∧ C13437 P ∧ C13446 P ∧ C13448 P ∧ C13457 P ∧ C13458 P ∧ C13459 P ∧ C13460 P ∧ C13470 P ∧ C13472 P ∧ C13481 P ∧ C13491 P ∧ C13493 P ∧ C13502 P ∧ C13505 P ∧ C13515 P ∧ C13517 P ∧ C13526 P ∧ C13536 P ∧ C13538 P ∧ C13544 P ∧ C13547 P ∧ C13548 P ∧ C13550 P

def Group4 (P : Nat → Prop) : Prop := C13555 P ∧ C13556 P ∧ C13560 P ∧ C13562 P ∧ C13571 P ∧ C13600 P ∧ C13605 P ∧ C13617 P ∧ C13629 P ∧ C13644 P ∧ C13651 P ∧ C13663 P ∧ C13675 P ∧ C13683 P ∧ C13692 P ∧ C13694 P ∧ C13703 P ∧ C13706 P ∧ C13716 P ∧ C13718 P ∧ C13727 P ∧ C13737 P ∧ C13739 P ∧ C13748 P

def Group5 (P : Nat → Prop) : Prop := C13751 P ∧ C13761 P ∧ C13763 P ∧ C13772 P ∧ C13782 P ∧ C13784 P ∧ C13793 P ∧ C13794 P ∧ C13796 P ∧ C13801 P ∧ C13802 P ∧ C13806 P ∧ C13808 P ∧ C13823 P ∧ C13846 P ∧ C14097 P ∧ C14109 P ∧ C14121 P ∧ C14136 P ∧ C14143 P ∧ C14155 P ∧ C14167 P ∧ C14175 P ∧ C14183 P

def Group6 (P : Nat → Prop) : Prop := C14186 P ∧ C14195 P ∧ C14198 P ∧ C14202 P ∧ C14208 P ∧ C14210 P ∧ C14223 P ∧ C14228 P ∧ C14231 P ∧ C14247 P ∧ C14253 P ∧ C14255 P ∧ C14268 P ∧ C14273 P ∧ C14276 P ∧ C14285 P ∧ C14288 P ∧ C14292 P ∧ C14298 P ∧ C14300 P ∧ C14313 P ∧ C14338 P ∧ C14343 P ∧ C14355 P

def Group7 (P : Nat → Prop) : Prop := C14367 P ∧ C14382 P ∧ C14385 P ∧ C14387 P ∧ C14397 P ∧ C14399 P ∧ C14409 P ∧ C14411 P ∧ C14420 P ∧ C14430 P ∧ C14432 P ∧ C14442 P ∧ C14444 P ∧ C14454 P ∧ C14456 P ∧ C14465 P ∧ C14475 P ∧ C14477 P ∧ C14486 P ∧ C14487 P ∧ C14489 P ∧ C14499 P ∧ C14501 P ∧ C14510 P

def Group8 (P : Nat → Prop) : Prop := C14520 P ∧ C14522 P ∧ C14528 P ∧ C14532 P ∧ C14534 P ∧ C14544 P ∧ C14546 P ∧ C14555 P ∧ C14584 P ∧ C14589 P ∧ C14601 P ∧ C14613 P ∧ C14628 P ∧ C14631 P ∧ C14633 P ∧ C14643 P ∧ C14645 P ∧ C14655 P ∧ C14657 P ∧ C14666 P ∧ C14676 P ∧ C14678 P ∧ C14687 P ∧ C14688 P

def Group9 (P : Nat → Prop) : Prop := C14690 P ∧ C14700 P ∧ C14702 P ∧ C14711 P ∧ C14721 P ∧ C14723 P ∧ C14732 P ∧ C14735 P ∧ C14745 P ∧ C14747 P ∧ C14756 P ∧ C14765 P ∧ C14766 P ∧ C14768 P ∧ C14777 P ∧ C14778 P ∧ C14780 P ∧ C14790 P ∧ C14792 P ∧ C14801 P ∧ C14830 P ∧ C14835 P ∧ C14847 P ∧ C14859 P

def Group10 (P : Nat → Prop) : Prop := C14874 P ∧ C14877 P ∧ C14879 P ∧ C14889 P ∧ C14891 P ∧ C14901 P ∧ C14903 P ∧ C14912 P ∧ C14921 P ∧ C14922 P ∧ C14924 P ∧ C14934 P ∧ C14936 P ∧ C14946 P ∧ C14948 P ∧ C14957 P ∧ C14966 P ∧ C14967 P ∧ C14969 P ∧ C14974 P ∧ C14986 P ∧ C14991 P ∧ C14993 P ∧ C15007 P

def Group11 (P : Nat → Prop) : Prop := C15011 P ∧ C15014 P ∧ C15031 P ∧ C15036 P ∧ C15038 P ∧ C15052 P ∧ C15076 P ∧ C15081 P ∧ C15093 P ∧ C15105 P ∧ C15120 P ∧ C15123 P ∧ C15125 P ∧ C15135 P ∧ C15137 P ∧ C15147 P ∧ C15149 P ∧ C15158 P ∧ C15167 P ∧ C15170 P ∧ C15179 P ∧ C15182 P ∧ C15192 P ∧ C15194 P

def Group12 (P : Nat → Prop) : Prop := C15203 P ∧ C15212 P ∧ C15215 P ∧ C15224 P ∧ C15227 P ∧ C15237 P ∧ C15239 P ∧ C15252 P ∧ C15257 P ∧ C15260 P ∧ C15270 P ∧ C15272 P ∧ C15282 P ∧ C15284 P ∧ C15293 P ∧ C15322 P ∧ C15327 P ∧ C15328 P ∧ C15329 P ∧ C15335 P ∧ C15336 P ∧ C15338 P ∧ C15347 P ∧ C15348 P

def Group13 (P : Nat → Prop) : Prop := C15350 P ∧ C15360 P ∧ C15362 P ∧ C15371 P ∧ C15374 P ∧ C15388 P ∧ C15390 P ∧ C15392 P ∧ C15402 P ∧ C15404 P ∧ C15414 P ∧ C15416 P ∧ C15432 P ∧ C15435 P ∧ C15437 P ∧ C15447 P ∧ C15449 P ∧ C15459 P ∧ C15461 P ∧ C15477 P ∧ C15480 P ∧ C15482 P ∧ C15491 P ∧ C15492 P

def Group14 (P : Nat → Prop) : Prop := C15494 P ∧ C15500 P ∧ C15504 P ∧ C15506 P ∧ C15515 P ∧ C15525 P ∧ C15527 P ∧ C15536 P ∧ C15539 P ∧ C15549 P ∧ C15551 P ∧ C15560 P ∧ C15570 P ∧ C15572 P ∧ C15578 P ∧ C15581 P ∧ C15582 P ∧ C15584 P ∧ C15590 P ∧ C15594 P ∧ C15596 P ∧ C15605 P ∧ C15634 P ∧ C15636 P

def Group15 (P : Nat → Prop) : Prop := C15638 P ∧ C15648 P ∧ C15650 P ∧ C15660 P ∧ C15662 P ∧ C15678 P ∧ C15681 P ∧ C15683 P ∧ C15693 P ∧ C15695 P ∧ C15705 P ∧ C15707 P ∧ C15723 P ∧ C15726 P ∧ C15728 P ∧ C15737 P ∧ C15740 P ∧ C15750 P ∧ C15752 P ∧ C15761 P ∧ C15770 P ∧ C15771 P ∧ C15773 P ∧ C15782 P

def Group16 (P : Nat → Prop) : Prop := C15785 P ∧ C15795 P ∧ C15797 P ∧ C15806 P ∧ C15815 P ∧ C15816 P ∧ C15818 P ∧ C15827 P ∧ C15830 P ∧ C15836 P ∧ C15840 P ∧ C15842 P ∧ C15857 P ∧ C15880 P ∧ C15882 P ∧ C15884 P ∧ C15894 P ∧ C15896 P ∧ C15906 P ∧ C15908 P ∧ C15924 P ∧ C15927 P ∧ C15929 P ∧ C15939 P

def Group17 (P : Nat → Prop) : Prop := C15941 P ∧ C15951 P ∧ C15953 P ∧ C15969 P ∧ C15971 P ∧ C15972 P ∧ C15974 P ∧ C15984 P ∧ C15986 P ∧ C15996 P ∧ C15998 P ∧ C16007 P ∧ C16016 P ∧ C16019 P ∧ C16036 P ∧ C16041 P ∧ C16043 P ∧ C16057 P ∧ C16061 P ∧ C16064 P ∧ C16081 P ∧ C16086 P ∧ C16088 P ∧ C16102 P

def Group18 (P : Nat → Prop) : Prop := C16126 P ∧ C16128 P ∧ C16130 P ∧ C16140 P ∧ C16142 P ∧ C16152 P ∧ C16154 P ∧ C16170 P ∧ C16173 P ∧ C16175 P ∧ C16185 P ∧ C16187 P ∧ C16197 P ∧ C16199 P ∧ C16215 P ∧ C16217 P ∧ C16220 P ∧ C16236 P ∧ C16242 P ∧ C16244 P ∧ C16257 P ∧ C16262 P ∧ C16265 P ∧ C16269 P

def Group19 (P : Nat → Prop) : Prop := C16270 P ∧ C16281 P ∧ C16287 P ∧ C16289 P ∧ C16302 P ∧ C16307 P ∧ C16310 P ∧ C16316 P ∧ C16326 P ∧ C16327 P ∧ C16332 P ∧ C16334 P ∧ C16347 P ∧ C16372 P ∧ C16373 P ∧ C16374 P ∧ C16376 P ∧ C16377 P ∧ C16378 P ∧ C16379 P ∧ C16380 P ∧ C16385 P ∧ C16386 P ∧ C16388 P

def Group20 (P : Nat → Prop) : Prop := C16397 P ∧ C16398 P ∧ C16400 P ∧ C16409 P ∧ C16410 P ∧ C16412 P ∧ C16417 P ∧ C16421 P ∧ C16424 P ∧ C16438 P ∧ C16439 P ∧ C16440 P ∧ C16441 P ∧ C16442 P ∧ C16443 P ∧ C16444 P ∧ C16445 P ∧ C16446 P ∧ C16451 P ∧ C16454 P ∧ C16463 P ∧ C16464 P ∧ C16466 P ∧ C16475 P

def Group21 (P : Nat → Prop) : Prop := C16476 P ∧ C16478 P ∧ C16487 P ∧ C16490 P ∧ C16504 P ∧ C16511 P ∧ C16520 P ∧ C16521 P ∧ C16522 P ∧ C16542 P ∧ C16545 P ∧ C16546 P ∧ C16553 P ∧ C16562 P ∧ C16565 P ∧ C16567 P ∧ C16583 P ∧ C16585 P ∧ C16602 P ∧ C16604 P ∧ C16605 P ∧ C16616 P ∧ C16621 P ∧ C16624 P

def Group22 (P : Nat → Prop) : Prop := C16632 P ∧ C16635 P ∧ C16638 P ∧ C16639 P ∧ C16681 P ∧ C16684 P ∧ C16686 P ∧ C16757 P ∧ C16839 P ∧ C16843 P ∧ C16875 P ∧ C16880 P ∧ C16909 P ∧ C16929 P ∧ C16934 P ∧ C16970 P ∧ C16976 P ∧ C17009 P ∧ C17015 P ∧ C17020 P ∧ C17024 P ∧ C17027 P ∧ C17029 P ∧ C17141 P

def Group23 (P : Nat → Prop) : Prop := C17146 P ∧ C17150 P ∧ C17153 P ∧ C17155 P ∧ C17339 P ∧ C17342 P ∧ C17344 P ∧ C17364 P ∧ C17405 P ∧ C17407 P ∧ C17449 P ∧ C17450 P ∧ C17451 P ∧ C17453 P ∧ C17454 P ∧ C17455 P ∧ C17472 P ∧ C17481 P ∧ C17645 P ∧ C17646 P ∧ C17647 P ∧ C17881 P ∧ C17925 P ∧ C17926 P

def Group24 (P : Nat → Prop) : Prop := C17927 P ∧ C17928 P ∧ C18085 P ∧ C18151 P ∧ C18201 P ∧ C18249 P ∧ C18250 P ∧ C18253 P ∧ C18339 P ∧ C18351 P ∧ C18352 P ∧ C18449 P ∧ C18450 P ∧ C18461 P ∧ C18462 P ∧ C18525 P ∧ C18526 P ∧ C18637 P ∧ C18670 P ∧ C18673 P ∧ C18674 P ∧ C18676 P ∧ C18677 P ∧ C18678 P

def Group25 (P : Nat → Prop) : Prop := C18679 P ∧ C18680 P ∧ C18681 P ∧ C18682 P ∧ C18683 P ∧ C18684 P ∧ C18685 P ∧ C18686 P ∧ C18687 P ∧ C18690 P ∧ C18691 P ∧ C18693 P ∧ C18695 P ∧ C18696 P ∧ C18697 P ∧ C18700 P ∧ C18702 P ∧ C18703 P ∧ C18704 P ∧ C18705 P ∧ C18707 P ∧ C18710 P ∧ C18712 P ∧ C18713 P

def Group26 (P : Nat → Prop) : Prop := C18714 P ∧ C18715 P ∧ C18716 P ∧ C18717 P ∧ C18718 P ∧ C18719 P ∧ C18720 P ∧ C18721 P ∧ C18723 P ∧ C18724 P ∧ C18727 P ∧ C18728 P ∧ C18730 P ∧ C18732 P ∧ C18733 P ∧ C18734 P ∧ C18735 P ∧ C18736 P ∧ C18737 P ∧ C18738 P ∧ C18740 P ∧ C18741 P ∧ C18743 P ∧ C18744 P

def Group27 (P : Nat → Prop) : Prop := C18745 P ∧ C18747 P ∧ C18748 P ∧ C18749 P ∧ C18750 P ∧ C18752 P ∧ C18753 P ∧ C18754 P ∧ C18756 P ∧ C18757 P ∧ C18758 P ∧ C18759 P ∧ C18760 P ∧ C18761 P ∧ C18762 P ∧ C18763 P ∧ C18764 P ∧ C18765 P ∧ C18766 P ∧ C18767 P ∧ C18768 P ∧ C18769 P ∧ C18771 P ∧ C18772 P

def Group28 (P : Nat → Prop) : Prop := C18776 P ∧ C18777 P ∧ C18778 P ∧ C18779 P ∧ C18782 P ∧ C18783 P ∧ C18784 P ∧ C18786 P ∧ C18787 P ∧ C18789 P ∧ C18790 P ∧ C18791 P ∧ C18792 P ∧ C18794 P ∧ C18797 P ∧ C18798 P ∧ C18799 P ∧ C18800 P ∧ C18801 P ∧ C18804 P ∧ C18805 P ∧ C18807 P ∧ C18809 P ∧ C18813 P

def Group29 (P : Nat → Prop) : Prop := C18814 P ∧ C18816 P ∧ C18817 P ∧ C18820 P ∧ C18821 P ∧ C18823 P ∧ C18825 P ∧ C18826 P ∧ C18827 P ∧ C18828 P ∧ C18830 P ∧ C18832 P ∧ C18834 P ∧ C18835 P ∧ C18836 P ∧ C18838 P ∧ C18839 P ∧ C18843 P ∧ C18844 P ∧ C18845 P ∧ C18846 P ∧ C18847 P ∧ C18848 P ∧ C18849 P

def Group30 (P : Nat → Prop) : Prop := C18851 P ∧ C18853 P ∧ C18855 P ∧ C18856 P ∧ C18859 P ∧ C18861 P ∧ C18862 P ∧ C18864 P ∧ C18865 P ∧ C18867 P ∧ C18868 P ∧ C18871 P ∧ C18872 P ∧ C18873 P ∧ C18874 P ∧ C18875 P ∧ C18876 P ∧ C18888 P ∧ C18890 P ∧ C18891 P ∧ C18892 P ∧ C18894 P ∧ C18896 P ∧ C18897 P

def Group31 (P : Nat → Prop) : Prop := C18898 P ∧ C18900 P ∧ C18905 P ∧ C18906 P ∧ C18907 P ∧ C18910 P ∧ C18911 P ∧ C18912 P ∧ C18913 P ∧ C18916 P ∧ C18917 P ∧ C18920 P ∧ C18921 P ∧ C18925 P ∧ C18928 P ∧ C18932 P ∧ C18933 P ∧ C18935 P ∧ C18940 P ∧ C18941 P ∧ C18942 P ∧ C18943 P ∧ C18954 P ∧ C18955 P

def Group32 (P : Nat → Prop) : Prop := C18959 P ∧ C18962 P ∧ C18964 P ∧ C18969 P ∧ C18971 P ∧ C18972 P ∧ C18973 P ∧ C18974 P ∧ C18975 P ∧ C18976 P ∧ C18978 P ∧ C18979 P ∧ C18980 P ∧ C18981 P ∧ C18984 P ∧ C18985 P ∧ C18986 P ∧ C18987 P ∧ C18988 P ∧ C18992 P ∧ C18994 P ∧ C18995 P ∧ C18997 P ∧ C18999 P

def Group33 (P : Nat → Prop) : Prop := C19001 P ∧ C19009 P ∧ C19010 P ∧ C19011 P ∧ C19012 P ∧ C19013 P ∧ C19017 P ∧ C19018 P ∧ C19020 P ∧ C19024 P ∧ C19026 P ∧ C19028 P ∧ C19031 P ∧ C19032 P ∧ C19033 P ∧ C19037 P ∧ C19038 P ∧ C19041 P ∧ C19045 P ∧ C19046 P ∧ C19052 P ∧ C19053 P ∧ C19056 P ∧ C19057 P

def Group34 (P : Nat → Prop) : Prop := C19061 P ∧ C19063 P ∧ C19066 P ∧ C19067 P ∧ C19068 P ∧ C19069 P ∧ C19070 P ∧ C19071 P ∧ C19072 P ∧ C19075 P ∧ C19078 P ∧ C19088 P ∧ C19089 P ∧ C19090 P ∧ C19091 P ∧ C19094 P ∧ C19100 P ∧ C19101 P ∧ C19102 P ∧ C19103 P ∧ C19106 P ∧ C19107 P ∧ C19108 P ∧ C19110 P

def Group35 (P : Nat → Prop) : Prop := C19111 P ∧ C19114 P ∧ C19118 P ∧ C19121 P ∧ C19124 P ∧ C19129 P ∧ C19130 P ∧ C19131 P ∧ C19132 P ∧ C19133 P ∧ C19134 P ∧ C19139 P ∧ C19140 P ∧ C19141 P ∧ C19142 P ∧ C19143 P ∧ C19144 P ∧ C19146 P ∧ C19147 P ∧ C19149 P ∧ C19153 P ∧ C19157 P ∧ C19169 P ∧ C19170 P

def Group36 (P : Nat → Prop) : Prop := C19171 P ∧ C19173 P ∧ C19176 P ∧ C19177 P ∧ C19178 P ∧ C19179 P ∧ C19181 P ∧ C19187 P ∧ C19188 P ∧ C19189 P ∧ C19190 P ∧ C19193 P ∧ C19194 P ∧ C19200 P ∧ C19202 P ∧ C19203 P ∧ C19204 P ∧ C19205 P ∧ C19207 P ∧ C19209 P ∧ C19210 P ∧ C19212 P ∧ C19213 P ∧ C19222 P

def Group37 (P : Nat → Prop) : Prop := C19223 P ∧ C19224 P ∧ C19226 P ∧ C19228 P ∧ C19229 P ∧ C19230 P ∧ C19232 P ∧ C19234 P ∧ C19236 P ∧ C19244 P ∧ C19245 P ∧ C19246 P ∧ C19247 P ∧ C19248 P ∧ C19261 P ∧ C19263 P ∧ C19264 P ∧ C19266 P ∧ C19267 P ∧ C19268 P ∧ C19270 P ∧ C19273 P ∧ C19274 P ∧ C19275 P

def Group38 (P : Nat → Prop) : Prop := C19277 P ∧ C19279 P ∧ C19281 P ∧ C19282 P ∧ C19283 P ∧ C19285 P ∧ C19287 P ∧ C19288 P ∧ C19289 P ∧ C19293 P ∧ C19294 P ∧ C19295 P ∧ C19296 P ∧ C19297 P ∧ C19298 P ∧ C19300 P ∧ C19301 P ∧ C19302 P ∧ C19305 P ∧ C19307 P ∧ C19313 P ∧ C19315 P ∧ C19316 P ∧ C19317 P

def Group39 (P : Nat → Prop) : Prop := C19318 P ∧ C19319 P ∧ C19320 P ∧ C19323 P ∧ C19325 P ∧ C19328 P ∧ C19329 P ∧ C19330 P ∧ C19331 P ∧ C19333 P ∧ C19341 P ∧ C19343 P ∧ C19344 P ∧ C19345 P ∧ C19346 P ∧ C19347 P ∧ C19349 P ∧ C19352 P ∧ C19354 P ∧ C19355 P ∧ C19356 P ∧ C19373 P ∧ C19378 P ∧ C19382 P

def Group40 (P : Nat → Prop) : Prop := C19383 P ∧ C19384 P ∧ C19386 P ∧ C19391 P ∧ C19392 P ∧ C19394 P ∧ C19395 P ∧ C19396 P ∧ C20861 P ∧ C20983 P

theorem no_assignment (P : Nat → Prop)
    (g0 : Group0 P)
    (g1 : Group1 P)
    (g2 : Group2 P)
    (g3 : Group3 P)
    (g4 : Group4 P)
    (g5 : Group5 P)
    (g6 : Group6 P)
    (g7 : Group7 P)
    (g8 : Group8 P)
    (g9 : Group9 P)
    (g10 : Group10 P)
    (g11 : Group11 P)
    (g12 : Group12 P)
    (g13 : Group13 P)
    (g14 : Group14 P)
    (g15 : Group15 P)
    (g16 : Group16 P)
    (g17 : Group17 P)
    (g18 : Group18 P)
    (g19 : Group19 P)
    (g20 : Group20 P)
    (g21 : Group21 P)
    (g22 : Group22 P)
    (g23 : Group23 P)
    (g24 : Group24 P)
    (g25 : Group25 P)
    (g26 : Group26 P)
    (g27 : Group27 P)
    (g28 : Group28 P)
    (g29 : Group29 P)
    (g30 : Group30 P)
    (g31 : Group31 P)
    (g32 : Group32 P)
    (g33 : Group33 P)
    (g34 : Group34 P)
    (g35 : Group35 P)
    (g36 : Group36 P)
    (g37 : Group37 P)
    (g38 : Group38 P)
    (g39 : Group39 P)
    (g40 : Group40 P)
    : False := by
  rcases g0 with ⟨cl1795, cl1797, cl1800, cl1810, cl1812, cl1819, cl1821, cl4411, cl4413, cl4900, cl4902, cl4905, cl4915, cl4917, cl4924, cl4926, cl4929, cl4939, cl4941, cl6652, cl6656, cl7378, cl7380, cl7930⟩
  rcases g1 with ⟨cl7934, cl8458, cl8460, cl8463, cl8470, cl8472, cl8500, cl8504, cl9424, cl9428, cl9550, cl9554, cl9559, cl9562, cl9566, cl10627, cl10631, cl10636, cl10639, cl10643, cl10753, cl10757, cl10762, cl10765⟩
  rcases g2 with ⟨cl10769, cl11434, cl11438, cl11443, cl11446, cl11450, cl12640, cl12642, cl13158, cl13160, cl13173, cl13182, cl13184, cl13193, cl13196, cl13205, cl13208, cl13222, cl13359, cl13371, cl13383, cl13398, cl13405, cl13417⟩
  rcases g3 with ⟨cl13429, cl13437, cl13446, cl13448, cl13457, cl13458, cl13459, cl13460, cl13470, cl13472, cl13481, cl13491, cl13493, cl13502, cl13505, cl13515, cl13517, cl13526, cl13536, cl13538, cl13544, cl13547, cl13548, cl13550⟩
  rcases g4 with ⟨cl13555, cl13556, cl13560, cl13562, cl13571, cl13600, cl13605, cl13617, cl13629, cl13644, cl13651, cl13663, cl13675, cl13683, cl13692, cl13694, cl13703, cl13706, cl13716, cl13718, cl13727, cl13737, cl13739, cl13748⟩
  rcases g5 with ⟨cl13751, cl13761, cl13763, cl13772, cl13782, cl13784, cl13793, cl13794, cl13796, cl13801, cl13802, cl13806, cl13808, cl13823, cl13846, cl14097, cl14109, cl14121, cl14136, cl14143, cl14155, cl14167, cl14175, cl14183⟩
  rcases g6 with ⟨cl14186, cl14195, cl14198, cl14202, cl14208, cl14210, cl14223, cl14228, cl14231, cl14247, cl14253, cl14255, cl14268, cl14273, cl14276, cl14285, cl14288, cl14292, cl14298, cl14300, cl14313, cl14338, cl14343, cl14355⟩
  rcases g7 with ⟨cl14367, cl14382, cl14385, cl14387, cl14397, cl14399, cl14409, cl14411, cl14420, cl14430, cl14432, cl14442, cl14444, cl14454, cl14456, cl14465, cl14475, cl14477, cl14486, cl14487, cl14489, cl14499, cl14501, cl14510⟩
  rcases g8 with ⟨cl14520, cl14522, cl14528, cl14532, cl14534, cl14544, cl14546, cl14555, cl14584, cl14589, cl14601, cl14613, cl14628, cl14631, cl14633, cl14643, cl14645, cl14655, cl14657, cl14666, cl14676, cl14678, cl14687, cl14688⟩
  rcases g9 with ⟨cl14690, cl14700, cl14702, cl14711, cl14721, cl14723, cl14732, cl14735, cl14745, cl14747, cl14756, cl14765, cl14766, cl14768, cl14777, cl14778, cl14780, cl14790, cl14792, cl14801, cl14830, cl14835, cl14847, cl14859⟩
  rcases g10 with ⟨cl14874, cl14877, cl14879, cl14889, cl14891, cl14901, cl14903, cl14912, cl14921, cl14922, cl14924, cl14934, cl14936, cl14946, cl14948, cl14957, cl14966, cl14967, cl14969, cl14974, cl14986, cl14991, cl14993, cl15007⟩
  rcases g11 with ⟨cl15011, cl15014, cl15031, cl15036, cl15038, cl15052, cl15076, cl15081, cl15093, cl15105, cl15120, cl15123, cl15125, cl15135, cl15137, cl15147, cl15149, cl15158, cl15167, cl15170, cl15179, cl15182, cl15192, cl15194⟩
  rcases g12 with ⟨cl15203, cl15212, cl15215, cl15224, cl15227, cl15237, cl15239, cl15252, cl15257, cl15260, cl15270, cl15272, cl15282, cl15284, cl15293, cl15322, cl15327, cl15328, cl15329, cl15335, cl15336, cl15338, cl15347, cl15348⟩
  rcases g13 with ⟨cl15350, cl15360, cl15362, cl15371, cl15374, cl15388, cl15390, cl15392, cl15402, cl15404, cl15414, cl15416, cl15432, cl15435, cl15437, cl15447, cl15449, cl15459, cl15461, cl15477, cl15480, cl15482, cl15491, cl15492⟩
  rcases g14 with ⟨cl15494, cl15500, cl15504, cl15506, cl15515, cl15525, cl15527, cl15536, cl15539, cl15549, cl15551, cl15560, cl15570, cl15572, cl15578, cl15581, cl15582, cl15584, cl15590, cl15594, cl15596, cl15605, cl15634, cl15636⟩
  rcases g15 with ⟨cl15638, cl15648, cl15650, cl15660, cl15662, cl15678, cl15681, cl15683, cl15693, cl15695, cl15705, cl15707, cl15723, cl15726, cl15728, cl15737, cl15740, cl15750, cl15752, cl15761, cl15770, cl15771, cl15773, cl15782⟩
  rcases g16 with ⟨cl15785, cl15795, cl15797, cl15806, cl15815, cl15816, cl15818, cl15827, cl15830, cl15836, cl15840, cl15842, cl15857, cl15880, cl15882, cl15884, cl15894, cl15896, cl15906, cl15908, cl15924, cl15927, cl15929, cl15939⟩
  rcases g17 with ⟨cl15941, cl15951, cl15953, cl15969, cl15971, cl15972, cl15974, cl15984, cl15986, cl15996, cl15998, cl16007, cl16016, cl16019, cl16036, cl16041, cl16043, cl16057, cl16061, cl16064, cl16081, cl16086, cl16088, cl16102⟩
  rcases g18 with ⟨cl16126, cl16128, cl16130, cl16140, cl16142, cl16152, cl16154, cl16170, cl16173, cl16175, cl16185, cl16187, cl16197, cl16199, cl16215, cl16217, cl16220, cl16236, cl16242, cl16244, cl16257, cl16262, cl16265, cl16269⟩
  rcases g19 with ⟨cl16270, cl16281, cl16287, cl16289, cl16302, cl16307, cl16310, cl16316, cl16326, cl16327, cl16332, cl16334, cl16347, cl16372, cl16373, cl16374, cl16376, cl16377, cl16378, cl16379, cl16380, cl16385, cl16386, cl16388⟩
  rcases g20 with ⟨cl16397, cl16398, cl16400, cl16409, cl16410, cl16412, cl16417, cl16421, cl16424, cl16438, cl16439, cl16440, cl16441, cl16442, cl16443, cl16444, cl16445, cl16446, cl16451, cl16454, cl16463, cl16464, cl16466, cl16475⟩
  rcases g21 with ⟨cl16476, cl16478, cl16487, cl16490, cl16504, cl16511, cl16520, cl16521, cl16522, cl16542, cl16545, cl16546, cl16553, cl16562, cl16565, cl16567, cl16583, cl16585, cl16602, cl16604, cl16605, cl16616, cl16621, cl16624⟩
  rcases g22 with ⟨cl16632, cl16635, cl16638, cl16639, cl16681, cl16684, cl16686, cl16757, cl16839, cl16843, cl16875, cl16880, cl16909, cl16929, cl16934, cl16970, cl16976, cl17009, cl17015, cl17020, cl17024, cl17027, cl17029, cl17141⟩
  rcases g23 with ⟨cl17146, cl17150, cl17153, cl17155, cl17339, cl17342, cl17344, cl17364, cl17405, cl17407, cl17449, cl17450, cl17451, cl17453, cl17454, cl17455, cl17472, cl17481, cl17645, cl17646, cl17647, cl17881, cl17925, cl17926⟩
  rcases g24 with ⟨cl17927, cl17928, cl18085, cl18151, cl18201, cl18249, cl18250, cl18253, cl18339, cl18351, cl18352, cl18449, cl18450, cl18461, cl18462, cl18525, cl18526, cl18637, cl18670, cl18673, cl18674, cl18676, cl18677, cl18678⟩
  rcases g25 with ⟨cl18679, cl18680, cl18681, cl18682, cl18683, cl18684, cl18685, cl18686, cl18687, cl18690, cl18691, cl18693, cl18695, cl18696, cl18697, cl18700, cl18702, cl18703, cl18704, cl18705, cl18707, cl18710, cl18712, cl18713⟩
  rcases g26 with ⟨cl18714, cl18715, cl18716, cl18717, cl18718, cl18719, cl18720, cl18721, cl18723, cl18724, cl18727, cl18728, cl18730, cl18732, cl18733, cl18734, cl18735, cl18736, cl18737, cl18738, cl18740, cl18741, cl18743, cl18744⟩
  rcases g27 with ⟨cl18745, cl18747, cl18748, cl18749, cl18750, cl18752, cl18753, cl18754, cl18756, cl18757, cl18758, cl18759, cl18760, cl18761, cl18762, cl18763, cl18764, cl18765, cl18766, cl18767, cl18768, cl18769, cl18771, cl18772⟩
  rcases g28 with ⟨cl18776, cl18777, cl18778, cl18779, cl18782, cl18783, cl18784, cl18786, cl18787, cl18789, cl18790, cl18791, cl18792, cl18794, cl18797, cl18798, cl18799, cl18800, cl18801, cl18804, cl18805, cl18807, cl18809, cl18813⟩
  rcases g29 with ⟨cl18814, cl18816, cl18817, cl18820, cl18821, cl18823, cl18825, cl18826, cl18827, cl18828, cl18830, cl18832, cl18834, cl18835, cl18836, cl18838, cl18839, cl18843, cl18844, cl18845, cl18846, cl18847, cl18848, cl18849⟩
  rcases g30 with ⟨cl18851, cl18853, cl18855, cl18856, cl18859, cl18861, cl18862, cl18864, cl18865, cl18867, cl18868, cl18871, cl18872, cl18873, cl18874, cl18875, cl18876, cl18888, cl18890, cl18891, cl18892, cl18894, cl18896, cl18897⟩
  rcases g31 with ⟨cl18898, cl18900, cl18905, cl18906, cl18907, cl18910, cl18911, cl18912, cl18913, cl18916, cl18917, cl18920, cl18921, cl18925, cl18928, cl18932, cl18933, cl18935, cl18940, cl18941, cl18942, cl18943, cl18954, cl18955⟩
  rcases g32 with ⟨cl18959, cl18962, cl18964, cl18969, cl18971, cl18972, cl18973, cl18974, cl18975, cl18976, cl18978, cl18979, cl18980, cl18981, cl18984, cl18985, cl18986, cl18987, cl18988, cl18992, cl18994, cl18995, cl18997, cl18999⟩
  rcases g33 with ⟨cl19001, cl19009, cl19010, cl19011, cl19012, cl19013, cl19017, cl19018, cl19020, cl19024, cl19026, cl19028, cl19031, cl19032, cl19033, cl19037, cl19038, cl19041, cl19045, cl19046, cl19052, cl19053, cl19056, cl19057⟩
  rcases g34 with ⟨cl19061, cl19063, cl19066, cl19067, cl19068, cl19069, cl19070, cl19071, cl19072, cl19075, cl19078, cl19088, cl19089, cl19090, cl19091, cl19094, cl19100, cl19101, cl19102, cl19103, cl19106, cl19107, cl19108, cl19110⟩
  rcases g35 with ⟨cl19111, cl19114, cl19118, cl19121, cl19124, cl19129, cl19130, cl19131, cl19132, cl19133, cl19134, cl19139, cl19140, cl19141, cl19142, cl19143, cl19144, cl19146, cl19147, cl19149, cl19153, cl19157, cl19169, cl19170⟩
  rcases g36 with ⟨cl19171, cl19173, cl19176, cl19177, cl19178, cl19179, cl19181, cl19187, cl19188, cl19189, cl19190, cl19193, cl19194, cl19200, cl19202, cl19203, cl19204, cl19205, cl19207, cl19209, cl19210, cl19212, cl19213, cl19222⟩
  rcases g37 with ⟨cl19223, cl19224, cl19226, cl19228, cl19229, cl19230, cl19232, cl19234, cl19236, cl19244, cl19245, cl19246, cl19247, cl19248, cl19261, cl19263, cl19264, cl19266, cl19267, cl19268, cl19270, cl19273, cl19274, cl19275⟩
  rcases g38 with ⟨cl19277, cl19279, cl19281, cl19282, cl19283, cl19285, cl19287, cl19288, cl19289, cl19293, cl19294, cl19295, cl19296, cl19297, cl19298, cl19300, cl19301, cl19302, cl19305, cl19307, cl19313, cl19315, cl19316, cl19317⟩
  rcases g39 with ⟨cl19318, cl19319, cl19320, cl19323, cl19325, cl19328, cl19329, cl19330, cl19331, cl19333, cl19341, cl19343, cl19344, cl19345, cl19346, cl19347, cl19349, cl19352, cl19354, cl19355, cl19356, cl19373, cl19378, cl19382⟩
  rcases g40 with ⟨cl19383, cl19384, cl19386, cl19391, cl19392, cl19394, cl19395, cl19396, cl20861, cl20983⟩
  have cl23359 := rup23359 P cl17645 cl1797
  have cl23361 := rup23361 P cl17646 cl1812
  have cl23363 := rup23363 P cl17647 cl1821
  have cl23769 := rup23769 P cl17881 cl4413
  have cl23843 := rup23843 P cl17925 cl4902
  have cl23845 := rup23845 P cl17926 cl4917
  have cl23847 := rup23847 P cl17927 cl4926
  have cl23849 := rup23849 P cl17928 cl4941
  have cl24113 := rup24113 P cl18085 cl6656
  have cl24189 := rup24189 P cl18151 cl7380
  have cl24268 := rup24268 P cl18201 cl7934
  have cl24363 := rup24363 P cl18249 cl8460
  have cl24365 := rup24365 P cl18250 cl8472
  have cl24370 := rup24370 P cl18253 cl8504
  have cl24478 := rup24478 P cl18339 cl9428
  have cl24490 := rup24490 P cl18351 cl9554
  have cl24492 := rup24492 P cl18352 cl9566
  have cl24681 := rup24681 P cl18449 cl10631
  have cl24683 := rup24683 P cl18450 cl10643
  have cl24689 := rup24689 P cl18461 cl10757
  have cl24691 := rup24691 P cl18462 cl10769
  have cl24725 := rup24725 P cl18525 cl11438
  have cl24727 := rup24727 P cl18526 cl11450
  have cl24823 := rup24823 P cl18637 cl12642
  have cl24841 := rup24841 P cl16686 cl18710
  have cl24842 := rup24842 P cl16757 cl18712
  have cl24843 := rup24843 P cl16638 cl18723
  have cl24844 := rup24844 P cl16583 cl18724
  have cl24846 := rup24846 P cl16875 cl18727
  have cl24847 := rup24847 P cl16970 cl18732
  have cl24848 := rup24848 P cl16545 cl18734
  have cl24849 := rup24849 P cl16632 cl18735
  have cl24850 := rup24850 P cl16970 cl18738
  have cl24852 := rup24852 P cl16976 cl18740
  have cl24853 := rup24853 P cl16976 cl18741
  have cl24855 := rup24855 P cl16970 cl18743
  have cl24856 := rup24856 P cl16934 cl18744
  have cl24857 := rup24857 P cl16929 cl18745
  have cl24859 := rup24859 P cl16880 cl18747
  have cl24860 := rup24860 P cl16843 cl18748
  have cl24861 := rup24861 P cl16843 cl18749
  have cl24862 := rup24862 P cl16757 cl18750
  have cl24864 := rup24864 P cl16681 cl18752
  have cl24865 := rup24865 P cl16638 cl18753
  have cl24866 := rup24866 P cl16635 cl18754
  have cl24868 := rup24868 P cl16545 cl18756
  have cl24869 := rup24869 P cl16976 cl16757 cl18759
  have cl24870 := rup24870 P cl16934 cl18763
  have cl24871 := rup24871 P cl16757 cl16686 cl16684 cl18764
  have cl24872 := rup24872 P cl24871 cl15081
  have cl24873 := rup24873 P cl17153 cl16976 cl18765
  have cl24874 := rup24874 P cl17153 cl16976 cl18766
  have cl24875 := rup24875 P cl17024 cl16681 cl18767
  have cl24876 := rup24876 P cl17481 cl17472 cl17450 cl18768
  have cl24877 := rup24877 P cl24876 cl14628
  have cl24878 := rup24878 P cl24876 cl15678
  have cl24879 := rup24879 P cl17027 cl16684 cl18769
  have cl24881 := rup24881 P cl17153 cl16976 cl18771
  have cl24882 := rup24882 P cl16757 cl16686 cl18772
  have cl24885 := rup24885 P cl17153 cl16976 cl18776
  have cl24886 := rup24886 P cl17153 cl16976 cl18777
  have cl24887 := rup24887 P cl17029 cl16585 cl18778
  have cl24888 := rup24888 P cl17027 cl16970 cl18779
  have cl24891 := rup24891 P cl16976 cl16970 cl18782
  have cl24892 := rup24892 P cl16976 cl16757 cl18783
  have cl24893 := rup24893 P cl16976 cl18784
  have cl24895 := rup24895 P cl16970 cl16635 cl18786
  have cl24896 := rup24896 P cl16934 cl18787
  have cl24898 := rup24898 P cl16757 cl16686 cl16684 cl18789
  have cl24899 := rup24899 P cl24898 cl16128
  have cl24900 := rup24900 P cl24899 cl16130
  have cl24901 := rup24901 P cl16757 cl16686 cl18790
  have cl24902 := rup24902 P cl16681 cl18791
  have cl24903 := rup24903 P cl16616 cl16542 cl18792
  have cl24905 := rup24905 P cl16686 cl16684 cl16681 cl18794
  have cl24908 := rup24908 P cl17481 cl17472 cl17454 cl17450 cl18797
  have cl24909 := rup24909 P cl24908 cl14874
  have cl24910 := rup24910 P cl24908 cl15924
  have cl24911 := rup24911 P cl16757 cl16686 cl16684 cl16681 cl18798
  have cl24912 := rup24912 P cl24911 cl14835
  have cl24913 := rup24913 P cl17155 cl16976 cl16511 cl18799
  have cl24914 := rup24914 P cl17150 cl17024 cl16621 cl18800
  have cl24915 := rup24915 P cl17481 cl17472 cl17455 cl17450 cl18801
  have cl24916 := rup24916 P cl24915 cl14382
  have cl24917 := rup24917 P cl24915 cl15432
  have cl24920 := rup24920 P cl17344 cl17024 cl16621 cl18804
  have cl24921 := rup24921 P cl17481 cl17472 cl17451 cl17450 cl18805
  have cl24922 := rup24922 P cl24921 cl13644
  have cl24923 := rup24923 P cl24921 cl15723
  have cl24925 := rup24925 P cl17155 cl17153 cl16976 cl18807
  have cl24927 := rup24927 P cl17344 cl17155 cl18809
  have cl24931 := rup24931 P cl17155 cl17153 cl16976 cl18813
  have cl24932 := rup24932 P cl17155 cl17153 cl16976 cl18814
  have cl24934 := rup24934 P cl17155 cl17029 cl16585 cl18816
  have cl24935 := rup24935 P cl17155 cl16976 cl16839 cl18817
  have cl24938 := rup24938 P cl17150 cl17024 cl16639 cl18820
  have cl24939 := rup24939 P cl17029 cl16686 cl16565 cl18821
  have cl24941 := rup24941 P cl17027 cl17024 cl16970 cl18823
  have cl24943 := rup24943 P cl16976 cl16757 cl16686 cl16684 cl18825
  have cl24944 := rup24944 P cl24943 cl16173
  have cl24945 := rup24945 P cl24944 cl16175
  have cl24946 := rup24946 P cl16757 cl16686 cl16684 cl16681 cl18826
  have cl24947 := rup24947 P cl24946 cl15882
  have cl24948 := rup24948 P cl24947 cl15884
  have cl24949 := rup24949 P cl16757 cl16686 cl16684 cl18827
  have cl24950 := rup24950 P cl16757 cl16686 cl16684 cl18828
  have cl24952 := rup24952 P cl17029 cl17027 cl17024 cl16970 cl18830
  have cl24954 := rup24954 P cl17029 cl17027 cl16970 cl16909 cl18832
  have cl24956 := rup24956 P cl17481 cl17472 cl17454 cl17453 cl17450 cl18834
  have cl24957 := rup24957 P cl24956 cl15120
  have cl24958 := rup24958 P cl24956 cl16170
  have cl24959 := rup24959 P cl17344 cl17155 cl17029 cl16585 cl18835
  have cl24960 := rup24960 P cl17027 cl17024 cl16684 cl16681 cl18836
  have cl24962 := rup24962 P cl17481 cl17472 cl17454 cl17451 cl17450 cl18838
  have cl24964 := rup24964 P cl24962 cl15969
  have cl24965 := rup24965 P cl17155 cl17153 cl16976 cl18839
  have cl24969 := rup24969 P cl17155 cl17153 cl17150 cl16976 cl18843
  have cl24970 := rup24970 P cl17481 cl17472 cl17455 cl17451 cl17450 cl18844
  have cl24971 := rup24971 P cl24970 cl13398
  have cl24972 := rup24972 P cl24970 cl15477
  have cl24973 := rup24973 P cl17029 cl17027 cl17024 cl16970 cl16585 cl18845
  have cl24974 := rup24974 P cl24973 cl14223
  have cl24975 := rup24975 P cl17029 cl17027 cl17024 cl16970 cl16583 cl18846
  have cl24976 := rup24976 P cl24975 cl14313
  have cl24977 := rup24977 P cl17029 cl17027 cl17024 cl16970 cl16621 cl18847
  have cl24978 := rup24978 P cl24977 cl13823
  have cl24979 := rup24979 P cl17155 cl16684 cl18848
  have cl24980 := rup24980 P cl17344 cl17155 cl17029 cl16585 cl18849
  have cl24982 := rup24982 P cl17344 cl17155 cl18851
  have cl24984 := rup24984 P cl17344 cl17029 cl17027 cl16970 cl16585 cl18853
  have cl24985 := rup24985 P cl24984 cl14208
  have cl24986 := rup24986 P cl24985 cl14210
  have cl24988 := rup24988 P cl17344 cl17027 cl17024 cl16970 cl16621 cl18855
  have cl24989 := rup24989 P cl24988 cl13806
  have cl24990 := rup24990 P cl24989 cl13808
  have cl24991 := rup24991 P cl17155 cl17153 cl16976 cl18856
  have cl24994 := rup24994 P cl17029 cl17027 cl17024 cl16970 cl16621 cl18859
  have cl24995 := rup24995 P cl24994 cl13560
  have cl24996 := rup24996 P cl24995 cl13562
  have cl24997 := rup24997 P cl24995 cl13571
  have cl25002 := rup25002 P cl17029 cl17027 cl17024 cl16970 cl16583 cl18861
  have cl25003 := rup25003 P cl25002 cl13470
  have cl25004 := rup25004 P cl25003 cl13472
  have cl25005 := rup25005 P cl25003 cl13481
  have cl25006 := rup25006 P cl17029 cl17027 cl17024 cl16970 cl18862
  have cl25008 := rup25008 P cl17029 cl17027 cl17024 cl16970 cl18864
  have cl25009 := rup25009 P cl17029 cl17027 cl17024 cl16970 cl18865
  have cl25011 := rup25011 P cl17029 cl17027 cl16970 cl16909 cl18867
  have cl25012 := rup25012 P cl17027 cl17024 cl17020 cl16970 cl18868
  have cl25015 := rup25015 P cl16976 cl16757 cl16686 cl16684 cl16681 cl18871
  have cl25016 := rup25016 P cl25015 cl15927
  have cl25017 := rup25017 P cl25016 cl15929
  have cl25018 := rup25018 P cl16976 cl16757 cl16686 cl16684 cl18872
  have cl25019 := rup25019 P cl16976 cl16757 cl16686 cl16684 cl18873
  have cl25020 := rup25020 P cl16757 cl16686 cl16684 cl16681 cl18874
  have cl25021 := rup25021 P cl17029 cl17027 cl17024 cl16970 cl18875
  have cl25022 := rup25022 P cl17344 cl17342 cl17029 cl17027 cl18876
  have cl25034 := rup25034 P cl17481 cl17472 cl17454 cl17453 cl17451 cl17450 cl18888
  have cl25035 := rup25035 P cl25034 cl14136
  have cl25036 := rup25036 P cl25034 cl16215
  have cl25038 := rup25038 P cl17155 cl17153 cl17150 cl17029 cl16976 cl16585 cl18890
  have cl25039 := rup25039 P cl25038 cl16257
  have cl25040 := rup25040 P cl17029 cl17027 cl17024 cl16970 cl16585 cl16583 cl18891
  have cl25041 := rup25041 P cl25040 cl14268
  have cl25042 := rup25042 P cl17155 cl17153 cl17150 cl17027 cl16976 cl16583 cl18892
  have cl25043 := rup25043 P cl25042 cl16347
  have cl25046 := rup25046 P cl17155 cl17153 cl17150 cl17024 cl16976 cl16621 cl18894
  have cl25047 := rup25047 P cl25046 cl15857
  have cl25049 := rup25049 P cl17407 cl17405 cl17342 cl17027 cl16970 cl16583 cl18896
  have cl25050 := rup25050 P cl25049 cl14298
  have cl25051 := rup25051 P cl25050 cl14300
  have cl25052 := rup25052 P cl17407 cl17405 cl17342 cl17027 cl16583 cl18897
  have cl25053 := rup25053 P cl17344 cl17155 cl17153 cl17029 cl16976 cl16585 cl18898
  have cl25054 := rup25054 P cl25053 cl16242
  have cl25055 := rup25055 P cl25054 cl16244
  have cl25057 := rup25057 P cl17344 cl17153 cl17150 cl17024 cl16976 cl16621 cl18900
  have cl25058 := rup25058 P cl25057 cl15840
  have cl25059 := rup25059 P cl25058 cl15842
  have cl25064 := rup25064 P cl17155 cl17153 cl17150 cl17029 cl16976 cl16585 cl18905
  have cl25065 := rup25065 P cl25064 cl15996
  have cl25066 := rup25066 P cl25065 cl15998
  have cl25067 := rup25067 P cl25065 cl16007
  have cl25068 := rup25068 P cl17155 cl17153 cl17150 cl17027 cl16976 cl16583 cl18906
  have cl25069 := rup25069 P cl25068 cl15504
  have cl25070 := rup25070 P cl25069 cl15506
  have cl25071 := rup25071 P cl25069 cl15515
  have cl25072 := rup25072 P cl17155 cl17153 cl17150 cl17024 cl16976 cl16621 cl18907
  have cl25073 := rup25073 P cl25072 cl15594
  have cl25074 := rup25074 P cl25073 cl15596
  have cl25075 := rup25075 P cl25073 cl15605
  have cl25078 := rup25078 P cl17029 cl17027 cl17024 cl17020 cl16970 cl18910
  have cl25079 := rup25079 P cl17029 cl17027 cl17024 cl17020 cl16970 cl18911
  have cl25080 := rup25080 P cl17029 cl17027 cl17024 cl16970 cl16621 cl16583 cl18912
  have cl25081 := rup25081 P cl25080 cl13515
  have cl25082 := rup25082 P cl25081 cl13517
  have cl25083 := rup25083 P cl25081 cl13526
  have cl25084 := rup25084 P cl17029 cl17027 cl17024 cl16970 cl16585 cl16583 cl18913
  have cl25085 := rup25085 P cl25084 cl13716
  have cl25086 := rup25086 P cl25085 cl13718
  have cl25087 := rup25087 P cl25085 cl13727
  have cl25090 := rup25090 P cl17029 cl17027 cl17024 cl16970 cl18916
  have cl25091 := rup25091 P cl17029 cl17027 cl16686 cl16684 cl16562 cl18917
  have cl25094 := rup25094 P cl16976 cl16757 cl16686 cl16684 cl16681 cl18920
  have cl25095 := rup25095 P cl16976 cl16757 cl16686 cl16684 cl16681 cl18921
  have cl25099 := rup25099 P cl17344 cl17155 cl17029 cl16686 cl16621 cl18925
  have cl25102 := rup25102 P cl17407 cl17405 cl17342 cl17027 cl16757 cl16686 cl16583 cl18928
  have cl25103 := rup25103 P cl25102 cl15093
  have cl25107 := rup25107 P cl17364 cl17155 cl17153 cl17029 cl17027 cl18932
  have cl25108 := rup25108 P cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl18933
  have cl25110 := rup25110 P cl17407 cl17405 cl17155 cl17153 cl18935
  have cl25115 := rup25115 P cl17407 cl17405 cl17342 cl17153 cl17027 cl16976 cl16583 cl18940
  have cl25116 := rup25116 P cl25115 cl16332
  have cl25117 := rup25117 P cl25116 cl16334
  have cl25118 := rup25118 P cl17407 cl17405 cl17342 cl17027 cl16970 cl16583 cl18941
  have cl25119 := rup25119 P cl17407 cl17405 cl17342 cl17027 cl16757 cl16686 cl16583 cl18942
  have cl25120 := rup25120 P cl25119 cl16140
  have cl25121 := rup25121 P cl25120 cl16142
  have cl25122 := rup25122 P cl17344 cl17155 cl17153 cl17029 cl16976 cl16585 cl18943
  have cl25133 := rup25133 P cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl18954
  have cl25134 := rup25134 P cl17344 cl17155 cl17029 cl17027 cl17024 cl16970 cl16585 cl18955
  have cl25138 := rup25138 P cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16909 cl18959
  have cl25141 := rup25141 P cl17153 cl17150 cl17029 cl17027 cl16976 cl16970 cl16909 cl18962
  have cl25143 := rup25143 P cl17155 cl17029 cl17027 cl16686 cl16585 cl18964
  have cl25148 := rup25148 P cl17155 cl17153 cl17150 cl17029 cl17027 cl16976 cl16585 cl16583 cl18969
  have cl25149 := rup25149 P cl25148 cl16302
  have cl25152 := rup25152 P cl17155 cl17153 cl17150 cl17027 cl17024 cl16976 cl16621 cl16583 cl18971
  have cl25153 := rup25153 P cl25152 cl16102
  have cl25154 := rup25154 P cl17153 cl17029 cl17027 cl16684 cl18972
  have cl25155 := rup25155 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17150 cl18973
  have cl25156 := rup25156 P cl17407 cl17405 cl17342 cl17153 cl17027 cl16976 cl16970 cl16583 cl18974
  have cl25157 := rup25157 P cl25156 cl15282
  have cl25158 := rup25158 P cl25157 cl15284
  have cl25159 := rup25159 P cl25157 cl15293
  have cl25160 := rup25160 P cl17407 cl17405 cl17342 cl17153 cl17027 cl16976 cl16583 cl18975
  have cl25161 := rup25161 P cl17407 cl17405 cl17342 cl17029 cl17027 cl17024 cl18976
  have cl25163 := rup25163 P cl17407 cl17405 cl17155 cl17153 cl16976 cl16757 cl18978
  have cl25164 := rup25164 P cl17344 cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16585 cl18979
  have cl25165 := rup25165 P cl25164 cl15192
  have cl25166 := rup25166 P cl25165 cl15194
  have cl25167 := rup25167 P cl25165 cl15203
  have cl25168 := rup25168 P cl17344 cl17155 cl17029 cl17027 cl17024 cl16970 cl16585 cl18980
  have cl25169 := rup25169 P cl17344 cl17155 cl17029 cl17027 cl16686 cl16684 cl16585 cl18981
  have cl25172 := rup25172 P cl17344 cl17153 cl17150 cl17027 cl17024 cl16976 cl16970 cl16621 cl18984
  have cl25173 := rup25173 P cl25172 cl14790
  have cl25174 := rup25174 P cl25173 cl14792
  have cl25175 := rup25175 P cl25173 cl14801
  have cl25176 := rup25176 P cl17344 cl17029 cl17027 cl17024 cl16970 cl16621 cl16585 cl16583 cl18985
  have cl25177 := rup25177 P cl25176 cl13761
  have cl25178 := rup25178 P cl25177 cl13763
  have cl25179 := rup25179 P cl25177 cl13772
  have cl25180 := rup25180 P cl17155 cl17153 cl17150 cl17029 cl17027 cl16976 cl16585 cl16583 cl18986
  have cl25181 := rup25181 P cl25180 cl15750
  have cl25182 := rup25182 P cl25181 cl15752
  have cl25183 := rup25183 P cl25181 cl15761
  have cl25184 := rup25184 P cl17155 cl17153 cl17150 cl17027 cl17024 cl16976 cl16621 cl16583 cl18987
  have cl25185 := rup25185 P cl25184 cl15549
  have cl25186 := rup25186 P cl25185 cl15551
  have cl25187 := rup25187 P cl25185 cl15560
  have cl25188 := rup25188 P cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16909 cl18988
  have cl25192 := rup25192 P cl17155 cl17029 cl16970 cl16909 cl18992
  have cl25194 := rup25194 P cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl18994
  have cl25195 := rup25195 P cl17029 cl17027 cl17024 cl17020 cl16970 cl16684 cl16681 cl18995
  have cl25197 := rup25197 P cl17344 cl17339 cl17155 cl17024 cl16686 cl16621 cl18997
  have cl25199 := rup25199 P cl17342 cl17339 cl16757 cl16686 cl16684 cl18999
  have cl25201 := rup25201 P cl17155 cl17153 cl17146 cl17141 cl17015 cl16976 cl19001
  have cl25209 := rup25209 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16757 cl16585 cl16583 cl19009
  have cl25210 := rup25210 P cl25209 cl15105
  have cl25211 := rup25211 P cl17407 cl17405 cl17342 cl17027 cl16757 cl16686 cl16684 cl16681 cl16583 cl19010
  have cl25212 := rup25212 P cl25211 cl14589
  have cl25213 := rup25213 P cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl19011
  have cl25214 := rup25214 P cl25213 cl14143
  have cl25215 := rup25215 P cl17155 cl17153 cl17150 cl17146 cl17141 cl16976 cl16757 cl16686 cl16684 cl19012
  have cl25216 := rup25216 P cl25215 cl14097
  have cl25217 := rup25217 P cl17344 cl17155 cl17029 cl17027 cl17024 cl16970 cl16686 cl19013
  have cl25221 := rup25221 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16970 cl16585 cl16583 cl19017
  have cl25222 := rup25222 P cl25221 cl14253
  have cl25223 := rup25223 P cl25222 cl14255
  have cl25224 := rup25224 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16757 cl16585 cl16583 cl19018
  have cl25225 := rup25225 P cl25224 cl16152
  have cl25226 := rup25226 P cl25225 cl16154
  have cl25230 := rup25230 P cl17407 cl17405 cl17342 cl17153 cl17027 cl16976 cl16757 cl16686 cl16583 cl19020
  have cl25231 := rup25231 P cl25230 cl16185
  have cl25232 := rup25232 P cl25231 cl16187
  have cl25236 := rup25236 P cl17407 cl17405 cl17342 cl17027 cl16757 cl16686 cl16684 cl16681 cl16583 cl19024
  have cl25237 := rup25237 P cl25236 cl15636
  have cl25238 := rup25238 P cl25237 cl15638
  have cl25240 := rup25240 P cl17407 cl17405 cl17155 cl17153 cl17029 cl17027 cl19026
  have cl25242 := rup25242 P cl17344 cl17155 cl17029 cl16976 cl16757 cl16686 cl16684 cl16585 cl19028
  have cl25245 := rup25245 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl19031
  have cl25246 := rup25246 P cl25245 cl14544
  have cl25247 := rup25247 P cl25246 cl14546
  have cl25248 := rup25248 P cl25246 cl14555
  have cl25249 := rup25249 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16585 cl19032
  have cl25250 := rup25250 P cl25249 cl14946
  have cl25251 := rup25251 P cl25250 cl14948
  have cl25252 := rup25252 P cl25250 cl14957
  have cl25253 := rup25253 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16583 cl19033
  have cl25254 := rup25254 P cl25253 cl14454
  have cl25255 := rup25255 P cl25254 cl14456
  have cl25256 := rup25256 P cl25254 cl14465
  have cl25260 := rup25260 P cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl19037
  have cl25261 := rup25261 P cl25260 cl15123
  have cl25262 := rup25262 P cl25261 cl15125
  have cl25263 := rup25263 P cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16684 cl19038
  have cl25266 := rup25266 P cl17146 cl17141 cl17029 cl17015 cl16621 cl19041
  have cl25270 := rup25270 P cl17407 cl17405 cl17344 cl17342 cl17027 cl17024 cl16757 cl16686 cl16621 cl16583 cl19045
  have cl25271 := rup25271 P cl25270 cl14847
  have cl25272 := rup25272 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17027 cl17015 cl16976 cl16684 cl19046
  have cl25280 := rup25280 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16585 cl16583 cl19052
  have cl25281 := rup25281 P cl25280 cl15252
  have cl25282 := rup25282 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl16583 cl19053
  have cl25283 := rup25283 P cl25282 cl15052
  have cl25286 := rup25286 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl19056
  have cl25287 := rup25287 P cl17407 cl17405 cl17344 cl17342 cl17027 cl17024 cl16757 cl16686 cl16621 cl16583 cl19057
  have cl25288 := rup25288 P cl25287 cl15894
  have cl25289 := rup25289 P cl25288 cl15896
  have cl25293 := rup25293 P cl17407 cl17405 cl17155 cl17153 cl17029 cl17027 cl16970 cl19061
  have cl25295 := rup25295 P cl17407 cl17153 cl17029 cl17027 cl17024 cl16970 cl16684 cl16624 cl19063
  have cl25298 := rup25298 P cl17344 cl17155 cl17029 cl17027 cl17024 cl16686 cl16684 cl16681 cl16585 cl19066
  have cl25299 := rup25299 P cl17344 cl17155 cl17029 cl16976 cl16757 cl16686 cl16684 cl16681 cl16585 cl19067
  have cl25300 := rup25300 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl16583 cl19068
  have cl25301 := rup25301 P cl25300 cl14499
  have cl25302 := rup25302 P cl25301 cl14501
  have cl25303 := rup25303 P cl25301 cl14510
  have cl25304 := rup25304 P cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16585 cl16583 cl19069
  have cl25305 := rup25305 P cl25304 cl14700
  have cl25306 := rup25306 P cl25305 cl14702
  have cl25307 := rup25307 P cl25305 cl14711
  have cl25308 := rup25308 P cl17155 cl17153 cl17146 cl17029 cl17027 cl16909 cl19070
  have cl25309 := rup25309 P cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl19071
  have cl25310 := rup25310 P cl25309 cl14877
  have cl25311 := rup25311 P cl25310 cl14879
  have cl25312 := rup25312 P cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl19072
  have cl25315 := rup25315 P cl17344 cl17342 cl17339 cl17155 cl17029 cl16686 cl16585 cl19075
  have cl25318 := rup25318 P cl17407 cl17405 cl17155 cl17153 cl17029 cl16976 cl19078
  have cl25328 := rup25328 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16621 cl16585 cl16583 cl19088
  have cl25329 := rup25329 P cl25328 cl14859
  have cl25330 := rup25330 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16621 cl16585 cl16583 cl19089
  have cl25331 := rup25331 P cl25330 cl14613
  have cl25332 := rup25332 P cl17407 cl17405 cl17344 cl17342 cl17027 cl17024 cl16757 cl16686 cl16684 cl16621 cl16583 cl19090
  have cl25333 := rup25333 P cl25332 cl14601
  have cl25334 := rup25334 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl16970 cl16684 cl19091
  have cl25337 := rup25337 P cl17344 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16621 cl16585 cl16583 cl19094
  have cl25338 := rup25338 P cl25337 cl16057
  have cl25344 := rup25344 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16585 cl16583 cl19100
  have cl25345 := rup25345 P cl25344 cl16287
  have cl25346 := rup25346 P cl25345 cl16289
  have cl25347 := rup25347 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl19101
  have cl25348 := rup25348 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl19102
  have cl25349 := rup25349 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17027 cl17024 cl16976 cl16621 cl16583 cl19103
  have cl25350 := rup25350 P cl25349 cl16086
  have cl25351 := rup25351 P cl25350 cl16088
  have cl25356 := rup25356 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16621 cl16585 cl16583 cl19106
  have cl25357 := rup25357 P cl25356 cl15660
  have cl25358 := rup25358 P cl25357 cl15662
  have cl25359 := rup25359 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16621 cl16585 cl16583 cl19107
  have cl25360 := rup25360 P cl25359 cl15906
  have cl25361 := rup25361 P cl25360 cl15908
  have cl25362 := rup25362 P cl17407 cl17405 cl17344 cl17342 cl17027 cl17024 cl16757 cl16686 cl16684 cl16621 cl16583 cl19108
  have cl25363 := rup25363 P cl25362 cl15648
  have cl25364 := rup25364 P cl25363 cl15650
  have cl25366 := rup25366 P cl17407 cl17405 cl17342 cl17153 cl17027 cl16976 cl16757 cl16686 cl16684 cl16681 cl16583 cl19110
  have cl25367 := rup25367 P cl25366 cl15681
  have cl25368 := rup25368 P cl25367 cl15683
  have cl25369 := rup25369 P cl17344 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16621 cl16585 cl16583 cl19111
  have cl25370 := rup25370 P cl25369 cl15795
  have cl25371 := rup25371 P cl25370 cl15797
  have cl25372 := rup25372 P cl25370 cl15806
  have cl25375 := rup25375 P cl17344 cl17155 cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16585 cl19114
  have cl25379 := rup25379 P cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl19118
  have cl25382 := rup25382 P cl17342 cl17339 cl17155 cl17153 cl17029 cl17027 cl16686 cl16684 cl19121
  have cl25385 := rup25385 P cl17344 cl17155 cl17153 cl17029 cl19124
  have cl25390 := rup25390 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16970 cl16684 cl19129
  have cl25391 := rup25391 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl17015 cl16976 cl16684 cl16681 cl19130
  have cl25392 := rup25392 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16686 cl16621 cl16585 cl16583 cl19131
  have cl25393 := rup25393 P cl25392 cl14367
  have cl25394 := rup25394 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19132
  have cl25395 := rup25395 P cl25394 cl14343
  have cl25396 := rup25396 P cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl19133
  have cl25397 := rup25397 P cl17344 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl16585 cl16583 cl19134
  have cl25398 := rup25398 P cl25397 cl15007
  have cl25403 := rup25403 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl16970 cl19139
  have cl25404 := rup25404 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16585 cl16583 cl19140
  have cl25405 := rup25405 P cl25404 cl15237
  have cl25406 := rup25406 P cl25405 cl15239
  have cl25407 := rup25407 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16757 cl16585 cl16583 cl19141
  have cl25408 := rup25408 P cl25407 cl16197
  have cl25409 := rup25409 P cl25408 cl16199
  have cl25410 := rup25410 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17027 cl17024 cl16976 cl16970 cl16621 cl16583 cl19142
  have cl25411 := rup25411 P cl25410 cl15036
  have cl25412 := rup25412 P cl25411 cl15038
  have cl25413 := rup25413 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16686 cl16621 cl16585 cl16583 cl19143
  have cl25414 := rup25414 P cl25413 cl15414
  have cl25415 := rup25415 P cl25414 cl15416
  have cl25416 := rup25416 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19144
  have cl25417 := rup25417 P cl25416 cl15390
  have cl25418 := rup25418 P cl25417 cl15392
  have cl25420 := rup25420 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16970 cl16684 cl19146
  have cl25421 := rup25421 P cl17407 cl17405 cl17342 cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16583 cl19147
  have cl25423 := rup25423 P cl17344 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl16585 cl16583 cl19149
  have cl25424 := rup25424 P cl25423 cl14745
  have cl25425 := rup25425 P cl25424 cl14747
  have cl25426 := rup25426 P cl25424 cl14756
  have cl25430 := rup25430 P cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl19153
  have cl25434 := rup25434 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl16909 cl19157
  have cl25446 := rup25446 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19169
  have cl25447 := rup25447 P cl25446 cl14355
  have cl25448 := rup25448 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16583 cl19170
  have cl25449 := rup25449 P cl25448 cl14155
  have cl25450 := rup25450 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17027 cl16976 cl16757 cl16686 cl16583 cl19171
  have cl25451 := rup25451 P cl25450 cl14109
  have cl25453 := rup25453 P cl17449 cl17407 cl17344 cl17155 cl17153 cl17029 cl17027 cl16909 cl19173
  have cl25456 := rup25456 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17027 cl17024 cl16976 cl16757 cl16686 cl16621 cl16583 cl19176
  have cl25457 := rup25457 P cl25456 cl15939
  have cl25458 := rup25458 P cl25457 cl15941
  have cl25459 := rup25459 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl17024 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19177
  have cl25460 := rup25460 P cl25459 cl15402
  have cl25461 := rup25461 P cl25460 cl15404
  have cl25462 := rup25462 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16583 cl19178
  have cl25463 := rup25463 P cl25462 cl15135
  have cl25464 := rup25464 P cl25463 cl15137
  have cl25465 := rup25465 P cl17407 cl17405 cl17342 cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16684 cl16583 cl19179
  have cl25467 := rup25467 P cl17344 cl17155 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16585 cl19181
  have cl25473 := rup25473 P cl17155 cl17153 cl17027 cl16976 cl16757 cl16686 cl16684 cl19187
  have cl25474 := rup25474 P cl17342 cl17339 cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16684 cl19188
  have cl25475 := rup25475 P cl17407 cl17405 cl17344 cl17342 cl17029 cl17027 cl16970 cl16621 cl19189
  have cl25476 := rup25476 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17029 cl17027 cl16970 cl19190
  have cl25479 := rup25479 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17146 cl17141 cl17015 cl16976 cl16684 cl19193
  have cl25480 := rup25480 P cl17155 cl17153 cl17146 cl17141 cl17020 cl17015 cl16976 cl16970 cl16686 cl16522 cl16521 cl19194
  have cl25486 := rup25486 P cl17155 cl17153 cl17146 cl17141 cl17029 cl17027 cl17015 cl16970 cl19200
  have cl25488 := rup25488 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl16976 cl16757 cl16585 cl16583 cl19202
  have cl25489 := rup25489 P cl25488 cl14121
  have cl25490 := rup25490 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl16970 cl16757 cl16686 cl16684 cl19203
  have cl25491 := rup25491 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl16970 cl16757 cl16686 cl16684 cl19204
  have cl25492 := rup25492 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16621 cl16585 cl16583 cl19205
  have cl25493 := rup25493 P cl25492 cl16041
  have cl25494 := rup25494 P cl25493 cl16043
  have cl25496 := rup25496 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17027 cl17024 cl16976 cl16757 cl16686 cl16684 cl16621 cl16583 cl19207
  have cl25497 := rup25497 P cl25496 cl15693
  have cl25498 := rup25498 P cl25497 cl15695
  have cl25500 := rup25500 P cl17407 cl17405 cl17342 cl17029 cl17027 cl17024 cl17020 cl16970 cl16757 cl16686 cl16684 cl16681 cl16583 cl19209
  have cl25501 := rup25501 P cl17344 cl17155 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16585 cl19210
  have cl25503 := rup25503 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl16970 cl16684 cl19212
  have cl25504 := rup25504 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl16970 cl16684 cl19213
  have cl25513 := rup25513 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16585 cl16583 cl19222
  have cl25514 := rup25514 P cl25513 cl14167
  have cl25515 := rup25515 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16583 cl19223
  have cl25516 := rup25516 P cl25515 cl13651
  have cl25517 := rup25517 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17027 cl16976 cl16757 cl16686 cl16684 cl16681 cl16583 cl19224
  have cl25518 := rup25518 P cl25517 cl13605
  have cl25520 := rup25520 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16970 cl16621 cl16585 cl16583 cl19226
  have cl25521 := rup25521 P cl25520 cl14991
  have cl25522 := rup25522 P cl25521 cl14993
  have cl25524 := rup25524 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16757 cl16621 cl16585 cl16583 cl19228
  have cl25525 := rup25525 P cl25524 cl15705
  have cl25526 := rup25526 P cl25525 cl15707
  have cl25527 := rup25527 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16757 cl16621 cl16585 cl16583 cl19229
  have cl25528 := rup25528 P cl25527 cl15951
  have cl25529 := rup25529 P cl25528 cl15953
  have cl25530 := rup25530 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16585 cl16583 cl19230
  have cl25531 := rup25531 P cl25530 cl15147
  have cl25532 := rup25532 P cl25531 cl15149
  have cl25533 := rup25533 P cl25531 cl15158
  have cl25535 := rup25535 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19232
  have cl25536 := rup25536 P cl25535 cl15435
  have cl25537 := rup25537 P cl25536 cl15437
  have cl25539 := rup25539 P cl17407 cl17405 cl17342 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16583 cl19234
  have cl25540 := rup25540 P cl25539 cl14631
  have cl25541 := rup25541 P cl25540 cl14633
  have cl25543 := rup25543 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16757 cl16686 cl16684 cl19236
  have cl25551 := rup25551 P cl17344 cl17155 cl17153 cl17029 cl17027 cl16976 cl16686 cl19244
  have cl25552 := rup25552 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17029 cl17027 cl16970 cl16684 cl16621 cl19245
  have cl25553 := rup25553 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17153 cl17029 cl17027 cl16970 cl16684 cl19246
  have cl25554 := rup25554 P cl17407 cl17405 cl17342 cl17339 cl17153 cl17029 cl17027 cl17024 cl16970 cl16757 cl16686 cl16684 cl19247
  have cl25555 := rup25555 P cl17407 cl17405 cl17342 cl17339 cl17153 cl17029 cl17027 cl17024 cl16970 cl16757 cl16686 cl16684 cl19248
  have cl25571 := rup25571 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl16976 cl16757 cl16621 cl16585 cl16583 cl19261
  have cl25572 := rup25572 P cl25571 cl13629
  have cl25574 := rup25574 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16757 cl16686 cl16621 cl16585 cl16583 cl19263
  have cl25575 := rup25575 P cl25574 cl15459
  have cl25576 := rup25576 P cl25575 cl15461
  have cl25577 := rup25577 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl19264
  have cl25579 := rup25579 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16621 cl16583 cl19266
  have cl25580 := rup25580 P cl25579 cl14889
  have cl25581 := rup25581 P cl25580 cl14891
  have cl25582 := rup25582 P cl17407 cl17405 cl17342 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17015 cl16976 cl16970 cl16684 cl19267
  have cl25583 := rup25583 P cl17407 cl17405 cl17342 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17015 cl16970 cl19268
  have cl25585 := rup25585 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl19270
  have cl25588 := rup25588 P cl17153 cl17146 cl17141 cl17020 cl17015 cl16604 cl16602 cl16585 cl16565 cl16546 cl19273
  have cl25589 := rup25589 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17146 cl17141 cl17020 cl17015 cl16976 cl16757 cl19274
  have cl25590 := rup25590 P cl17344 cl17155 cl17153 cl17029 cl17027 cl16976 cl16686 cl16684 cl19275
  have cl25592 := rup25592 P cl17344 cl17155 cl17153 cl17029 cl17027 cl16976 cl16686 cl16684 cl19277
  have cl25594 := rup25594 P cl17344 cl17153 cl17029 cl17027 cl16976 cl16909 cl16686 cl16621 cl19279
  have cl25596 := rup25596 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17141 cl17020 cl17015 cl16976 cl16757 cl16684 cl19281
  have cl25597 := rup25597 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17141 cl17020 cl17015 cl16976 cl16757 cl16684 cl19282
  have cl25598 := rup25598 P cl17155 cl17153 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl19283
  have cl25600 := rup25600 P cl17155 cl17153 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl17009 cl16970 cl19285
  have cl25603 := rup25603 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16621 cl16585 cl16583 cl19287
  have cl25604 := rup25604 P cl25603 cl13675
  have cl25605 := rup25605 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16621 cl16583 cl19288
  have cl25606 := rup25606 P cl25605 cl13663
  have cl25607 := rup25607 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl16976 cl16757 cl16686 cl16684 cl16621 cl16583 cl19289
  have cl25608 := rup25608 P cl25607 cl13617
  have cl25612 := rup25612 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16621 cl16585 cl16583 cl19293
  have cl25613 := rup25613 P cl25612 cl14655
  have cl25614 := rup25614 P cl25613 cl14657
  have cl25615 := rup25615 P cl25613 cl14666
  have cl25616 := rup25616 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16621 cl16585 cl16583 cl19294
  have cl25617 := rup25617 P cl25616 cl14901
  have cl25618 := rup25618 P cl25617 cl14903
  have cl25619 := rup25619 P cl25617 cl14912
  have cl25620 := rup25620 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl16976 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19295
  have cl25621 := rup25621 P cl25620 cl15447
  have cl25622 := rup25622 P cl25621 cl15449
  have cl25623 := rup25623 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16621 cl16583 cl19296
  have cl25624 := rup25624 P cl25623 cl14643
  have cl25625 := rup25625 P cl25624 cl14645
  have cl25626 := rup25626 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl19297
  have cl25627 := rup25627 P cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl19298
  have cl25629 := rup25629 P cl17153 cl17141 cl17029 cl17027 cl17020 cl17015 cl16976 cl16970 cl16757 cl16684 cl16605 cl16585 cl16567 cl16553 cl16546 cl16520 cl19300
  have cl25630 := rup25630 P cl17407 cl17405 cl17344 cl17153 cl17029 cl17027 cl16976 cl16909 cl16621 cl19301
  have cl25631 := rup25631 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl19302
  have cl25634 := rup25634 P cl17344 cl17153 cl17029 cl17027 cl17024 cl16976 cl16686 cl16684 cl19305
  have cl25636 := rup25636 P cl17344 cl17153 cl17029 cl17027 cl17024 cl16976 cl16686 cl16684 cl19307
  have cl25642 := rup25642 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl17020 cl17015 cl17009 cl16976 cl16970 cl16757 cl16585 cl16583 cl19313
  have cl25643 := rup25643 P cl25642 cl14175
  have cl25645 := rup25645 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16621 cl16585 cl16583 cl19315
  have cl25646 := rup25646 P cl25645 cl13429
  have cl25647 := rup25647 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19316
  have cl25648 := rup25648 P cl25647 cl13405
  have cl25649 := rup25649 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl16976 cl16757 cl16686 cl16621 cl16585 cl16583 cl19317
  have cl25650 := rup25650 P cl25649 cl13383
  have cl25651 := rup25651 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl16976 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19318
  have cl25652 := rup25652 P cl25651 cl13359
  have cl25653 := rup25653 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16621 cl16585 cl16583 cl19319
  have cl25654 := rup25654 P cl25653 cl14409
  have cl25655 := rup25655 P cl25654 cl14411
  have cl25656 := rup25656 P cl25654 cl14420
  have cl25657 := rup25657 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16585 cl16583 cl19320
  have cl25658 := rup25658 P cl25657 cl14385
  have cl25659 := rup25659 P cl25658 cl14387
  have cl25662 := rup25662 P cl17344 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl16585 cl19323
  have cl25664 := rup25664 P cl17405 cl17344 cl17153 cl17029 cl17027 cl16976 cl16909 cl16684 cl16621 cl19325
  have cl25667 := rup25667 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17155 cl17153 cl17029 cl16976 cl16684 cl19328
  have cl25668 := rup25668 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17155 cl17153 cl17029 cl16976 cl19329
  have cl25669 := rup25669 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl16976 cl16970 cl16909 cl19330
  have cl25670 := rup25670 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16684 cl19331
  have cl25672 := rup25672 P cl17407 cl17405 cl17342 cl17153 cl17146 cl17141 cl17029 cl17027 cl17020 cl17015 cl16970 cl16684 cl16621 cl19333
  have cl25681 := rup25681 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17150 cl17146 cl17141 cl17027 cl17024 cl17020 cl17015 cl17009 cl16976 cl16970 cl16757 cl16621 cl16585 cl16583 cl19341
  have cl25682 := rup25682 P cl25681 cl13683
  have cl25684 := rup25684 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19343
  have cl25685 := rup25685 P cl25684 cl13417
  have cl25686 := rup25686 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl16976 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19344
  have cl25687 := rup25687 P cl25686 cl13371
  have cl25688 := rup25688 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17029 cl17027 cl17024 cl17020 cl16976 cl16970 cl16757 cl16686 cl16684 cl16621 cl16585 cl16583 cl19345
  have cl25689 := rup25689 P cl25688 cl14397
  have cl25690 := rup25690 P cl25689 cl14399
  have cl25691 := rup25691 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16684 cl16681 cl19346
  have cl25692 := rup25692 P cl17407 cl17405 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16970 cl16684 cl19347
  have cl25694 := rup25694 P cl17344 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl16681 cl16585 cl19349
  have cl25697 := rup25697 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17155 cl17153 cl17029 cl16976 cl16686 cl16684 cl19352
  have cl25699 := rup25699 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl16976 cl16970 cl16909 cl19354
  have cl25700 := rup25700 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17029 cl17027 cl16976 cl16970 cl16684 cl19355
  have cl25701 := rup25701 P cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl16976 cl16970 cl16757 cl16686 cl16684 cl19356
  have cl25718 := rup25718 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17146 cl17141 cl17029 cl17015 cl16976 cl16970 cl16909 cl19373
  have cl25723 := rup25723 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17029 cl17024 cl17020 cl17015 cl16976 cl19378
  have cl25727 := rup25727 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17150 cl17146 cl17141 cl17029 cl17027 cl17024 cl17020 cl17015 cl17009 cl16976 cl16970 cl16757 cl16686 cl16621 cl16585 cl16583 cl19382
  have cl25728 := rup25728 P cl25727 cl13437
  have cl25729 := rup25729 P cl17407 cl17405 cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17029 cl17027 cl17020 cl17015 cl16976 cl16970 cl16757 cl16684 cl19383
  have cl25730 := rup25730 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17146 cl17141 cl17029 cl17015 cl16976 cl16970 cl16909 cl19384
  have cl25732 := rup25732 P cl17407 cl17405 cl17344 cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17029 cl17024 cl17020 cl17015 cl16976 cl16684 cl19386
  have cl25737 := rup25737 P cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17020 cl17015 cl16976 cl16757 cl16686 cl16684 cl19391
  have cl25738 := rup25738 P cl17342 cl17339 cl17155 cl17153 cl17146 cl17141 cl17020 cl17015 cl16976 cl16757 cl16686 cl16684 cl19392
  have cl25740 := rup25740 P cl17407 cl17405 cl17344 cl17342 cl17153 cl17146 cl17141 cl17029 cl17027 cl17020 cl17015 cl16970 cl16757 cl16684 cl16621 cl19394
  have cl25741 := rup25741 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17146 cl17141 cl17029 cl17015 cl16976 cl16970 cl16909 cl19395
  have cl25742 := rup25742 P cl17407 cl17405 cl17344 cl17342 cl17155 cl17153 cl17146 cl17141 cl17029 cl17015 cl16976 cl16970 cl16909 cl19396
  have cl26750 := rup26750 P cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl25501 cl14430 cl14432 cl25467 cl14475 cl14477 cl25108 cl14528 cl14487 cl24844 cl24914 cl14489 cl14532 cl14442 cl14534 cl14444 cl14584
  have cl26753 := rup26753 P cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl25175 cl25174 cl25426 cl25425 cl25307 cl25306 cl25625 cl25614 cl25615 cl25541 cl25333 cl25331 cl24877 cl25212 cl18678 cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl26750 cl25168 cl15782 cl15785 cl24980 cl14732 cl14735 cl24931 cl13502 cl13505 cl25694 cl13446 cl13448 cl25662 cl13491 cl13493 cl25379 cl14676 cl14678 cl25312 cl14721 cl14723 cl25133 cl14766 cl14768 cl25094 cl15726 cl15728 cl25018 cl15771 cl15773 cl24892 cl15816 cl15818 cl25396 cl13544 cl13556 cl24885 cl13600 cl14778 cl13460 cl14780 cl13457 cl14830 cl24927 cl14690 cl15827 cl14688 cl15830 cl24861 cl15880 cl15737 cl15740
  have cl26754 := rup26754 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl25075 cl25074 cl25187 cl25186 cl25071 cl25070 cl25622 cl25576 cl24972 cl25537 cl25461 cl25418 cl24917 cl25415 cl18682 cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl24869 cl24892 cl25018 cl25094 cl25242 cl25299 cl25430 cl25585 cl25627 cl15578 cl15816 cl15771 cl15726 cl15525 cl15480 cl13782 cl13737 cl13692 cl15818 cl15773 cl15728 cl15527 cl15482 cl13784 cl13739 cl13694 cl26750 cl24860 cl25122 cl25168 cl15536 cl13748 cl15782 cl15539 cl13751 cl15785 cl26753 cl13793 cl13796 cl13846 cl13706 cl13703 cl24887 cl18736 cl15581 cl18693 cl15584 cl15836 cl15634 cl15880 cl15494 cl15740 cl15492 cl15737 cl24934
  have cl26755 := rup26755 P cl26754 cl16487
  have cl26757 := rup26757 P cl26755 cl16490
  have cl26758 := rup26758 P cl25075 cl25074 cl25187 cl25186 cl25071 cl25070 cl25622 cl25576 cl24972 cl25537 cl25461 cl25418 cl24917 cl25415 cl18682 cl24853 cl25019 cl25095 cl24882 cl15525 cl15480 cl15570 cl15527 cl15482 cl15572 cl15634
  have cl26760 := rup26760 P cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl24952 cl14442 cl14444 cl15492 cl15494 cl24860 cl15536 cl15539 cl24853 cl26758 cl18704 cl15584 cl25194 cl25263 cl15581 cl15582 cl14520 cl24960 cl14475 cl18736 cl14522 cl14430 cl14477 cl13459 cl14432 cl18737 cl14584 cl14486 cl14489
  have cl26761 := rup26761 P cl26757 cl18687 cl13550 cl13547 cl24932 cl14532 cl14534 cl13555 cl24934 cl25090 cl16439 cl25138 cl16442 cl16451 cl16454 cl26760 cl16475 cl20983 cl16478 cl25110 cl16504 cl24881 cl16466 cl16463
  have cl26762 := rup26762 P cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl16326 cl25737 cl25738 cl16307 cl16217 cl16310 cl16220 cl16372
  have cl26763 := rup26763 P cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl16326 cl25588 cl25723 cl16307 cl16217 cl16310 cl16220 cl16372
  have cl26764 := rup26764 P cl26757 cl18687 cl18686 cl18681 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl25075 cl25074 cl25187 cl25186 cl25071 cl25070 cl25622 cl25576 cl24972 cl25537 cl25461 cl25418 cl24917 cl25415 cl18682 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl25020 cl16421 cl16424 cl16269 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13555 cl25122 cl13748 cl13751 cl24860 cl15536 cl15539 cl16475 cl25107 cl20983 cl16478 cl15335 cl24846 cl25110 cl15338 cl16385 cl20861 cl16397 cl24881 cl16388 cl24859 cl16400 cl16463 cl16451 cl16466 cl16454 cl16504 cl16442 cl16443 cl16444 cl16445 cl16446 cl16439 cl16440 cl18697 cl18721 cl15328 cl16378 cl24991 cl16438 cl13703 cl16412 cl16417 cl13706 cl16409 cl16410 cl24855 cl24901 cl24950 cl25194 cl25263 cl25199 cl25474 cl25217 cl15360 cl15570 cl15525 cl14520 cl14475 cl15480 cl14430 cl15371 cl15362 cl15572 cl15527 cl14522 cl14477 cl15482 cl14432 cl15374 cl15388 cl15350 cl15347 cl15348 cl25161 cl24969 cl18736 cl18757 cl14442 cl15581 cl16236 cl14444 cl15584 cl14584 cl15634 cl14489 cl15494 cl14486 cl15492 cl26762 cl13692 cl13694 cl26763 cl13782 cl24848 cl13784 cl13737 cl13846 cl13739
  have cl26765 := rup26765 P cl24268 cl24189 cl18686 cl18681 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl13550 cl13548 cl13802 cl13556 cl25122 cl13748 cl13751 cl16442 cl16444 cl16439 cl16440 cl18697 cl15328 cl16378 cl25163 cl24991 cl7930 cl13703 cl7378 cl13706 cl24979 cl16385 cl16388 cl16438 cl16400 cl16397 cl16398 cl24888 cl18733 cl15348 cl15335 cl15350 cl15338 cl15388 cl15374 cl15371 cl24866 cl24903 cl25543 cl13782 cl13692 cl13737 cl13784 cl13694 cl13739 cl13846
  have cl26766 := rup26766 P cl24268 cl24189 cl18686 cl26757 cl18687 cl16439 cl16440 cl16378 cl25188 cl25163 cl16451 cl7930 cl16454 cl7378 cl24979 cl16385 cl16388 cl16438 cl16400 cl16397 cl16398 cl25155 cl24856 cl16476 cl16463 cl16478 cl16466 cl16504
  have cl26767 := rup26767 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl13782 cl25382 cl13784 cl13692 cl13846 cl13694
  have cl26768 := rup26768 P cl23361 cl24683 cl23359 cl24681 cl24365 cl24727 cl24363 cl24725 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl24478 cl23363 cl25159 cl25158 cl25281 cl25406 cl25167 cl25166 cl25533 cl25532 cl25464 cl25262 cl25210 cl25103 cl24957 cl24872 cl18680 cl25596 cl8458 cl11434 cl25597 cl8463 cl8470 cl11446 cl11443 cl18715 cl1795 cl10627 cl18716 cl1800 cl1810 cl10639 cl10636 cl25434 cl15224 cl15227 cl18730 cl14202 cl25718 cl25669 cl25730 cl25699 cl25741 cl25742 cl15167 cl14183 cl15212 cl14228 cl14273 cl15257 cl15170 cl14186 cl15215 cl14231 cl14276 cl15260 cl14338 cl14288 cl14285 cl24852 cl25318 cl15270 cl9424 cl15272 cl1819 cl15322 cl25385 cl15182 cl15179
  have cl26769 := rup26769 P cl18681 cl23359 cl24681 cl23361 cl24683 cl25283 cl25412 cl25398 cl25522 cl25252 cl25251 cl25619 cl25618 cl25581 cl25329 cl25311 cl25271 cl24909 cl24912 cl18679 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl13548 cl18730 cl14202 cl24965 cl14247 cl15327 cl13547 cl24932 cl18719 cl14934 cl14936 cl18704 cl25194 cl24960 cl14430 cl14432 cl25263 cl14475 cl14477 cl14520 cl14522 cl14532 cl14534 cl24959 cl14986 cl15031 cl24866 cl25479 cl15371 cl15011 cl15374 cl15014 cl15388 cl15338 cl15335 cl18715 cl18716 cl1795 cl1800 cl10627 cl1810 cl10639 cl10636 cl25589 cl14922 cl14924 cl15076 cl14969 cl14966 cl26768 cl14486 cl14489 cl14584 cl14444 cl14442 cl24969 cl14292 cl25476 cl25553 cl25729 cl14183 cl14228 cl14273 cl14186 cl14231 cl14276 cl14338
  have cl26770 := rup26770 P cl26757 cl18687 cl18686 cl16410 cl16412 cl13548 cl13802 cl25122 cl13748 cl13751 cl24888 cl25155 cl15348 cl16476 cl15350 cl16478 cl16504 cl16466 cl16463 cl24856 cl16398 cl16400 cl16438 cl16376 cl16377 cl16379 cl16373 cl16374 cl24991 cl13703 cl13706 cl26769 cl24848 cl26767 cl13737 cl13739
  have cl26771 := rup26771 P cl24848 cl26767 cl13737 cl13739
  have cl26772 := rup26772 P cl24268 cl24189 cl18686 cl26757 cl18687 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl24853 cl16410 cl16412 cl26766 cl24891 cl15360 cl15362 cl13548 cl13802 cl25122 cl13748 cl13751 cl25188 cl25163 cl16441 cl16451 cl7930 cl16454 cl7378 cl24979 cl16385 cl16388 cl26770 cl16397 cl24881 cl16400 cl16463 cl16438 cl16466 cl16376 cl16377 cl16379 cl16504 cl16373 cl16374 cl16478 cl24965 cl24991 cl18730 cl16476 cl14247 cl13703 cl14202 cl13706 cl26771 cl26769 cl15350 cl15347 cl15348 cl25667 cl25668 cl25697 cl24893 cl14228 cl14183 cl14273 cl14285 cl14231 cl14186 cl14276 cl14288 cl14338
  have cl26773 := rup26773 P cl18681 cl16397 cl16398 cl24888 cl18733 cl15348 cl15335 cl15350 cl15338 cl15388
  have cl26774 := rup26774 P cl18686 cl18681 cl26773 cl16400 cl16438 cl16388 cl16385 cl24920 cl24941 cl24888 cl15336 cl15348 cl15338 cl15350 cl15388
  have cl26775 := rup26775 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl18686 cl26757 cl18687 cl26761 cl18691 cl16281 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13556 cl25122 cl13748 cl13751 cl24864 cl25020 cl18690 cl16421 cl16424 cl26764 cl24853 cl24891 cl26760 cl16410 cl15360 cl16412 cl15362 cl26765 cl26772 cl18696 cl15328 cl16378 cl26774 cl15374 cl15371 cl24866 cl24903 cl25543 cl13782 cl13692 cl13737 cl13784 cl13694 cl13739 cl13846 cl13706 cl13703 cl24991 cl24954 cl25141 cl16385 cl16451 cl16388 cl16454 cl16438 cl16400 cl16397 cl16398 cl25155 cl24856 cl16476 cl16463 cl16478 cl16466 cl16504
  have cl26776 := rup26776 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl18686 cl26757 cl18687 cl16378 cl15328 cl24949 cl16421 cl16424 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13556 cl13555 cl25122 cl13748 cl13751 cl25052 cl25110 cl16410 cl16476 cl20983 cl16412 cl16478 cl26760 cl26765 cl26774 cl15374 cl15371 cl24866 cl24903 cl25543 cl13782 cl13692 cl13737 cl13784 cl13694 cl13739 cl13846 cl13706 cl13703 cl24991 cl24954 cl25141 cl16385 cl16451 cl16388 cl16454 cl16438 cl16504 cl16400 cl16466 cl16398 cl16463 cl24886
  have cl26777 := rup26777 P cl18686 cl26757 cl18687 cl18681 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl25075 cl25074 cl25187 cl25186 cl25071 cl25070 cl25622 cl25576 cl24972 cl25537 cl25461 cl25418 cl24917 cl25415 cl18682 cl16378 cl15328 cl15771 cl24949 cl16421 cl16424 cl15770 cl26761 cl18691 cl16281 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13556 cl18705 cl25122 cl13748 cl13751 cl24860 cl15536 cl15539 cl26776 cl16397 cl18702 cl24873 cl24881 cl24920 cl16400 cl18733 cl24938 cl16463 cl16385 cl15335 cl16451 cl16466 cl16388 cl15338 cl16454 cl16438 cl16412 cl16409 cl16410 cl24901 cl24950 cl25194 cl25263 cl24853 cl15570 cl15525 cl14520 cl24960 cl14475 cl16475 cl15572 cl15527 cl14522 cl14430 cl14477 cl16478 cl14432 cl16504 cl16442 cl16443 cl16444 cl16445 cl16446 cl16440 cl25143 cl18697 cl18721 cl25315 cl25197 cl15371 cl24991 cl15480 cl16270 cl15374 cl13703 cl15482 cl15388 cl13706 cl15350 cl26771 cl15347 cl15348 cl25161 cl24969 cl18736 cl18757 cl14442 cl15581 cl16236 cl14444 cl15584 cl14584 cl15634 cl14489 cl15494 cl14486 cl15492 cl26763
  have cl26778 := rup26778 P cl18686 cl15771 cl24949 cl16421 cl16424 cl16378 cl26777 cl15362 cl15360 cl24855 cl25118 cl16409 cl16397 cl24920 cl16412 cl16400 cl16385 cl16438 cl16388
  have cl26779 := rup26779 P cl26757 cl18687 cl25138 cl16451 cl16454 cl16439 cl16442 cl24847 cl24891 cl25160 cl16475 cl16463 cl16478 cl16466 cl16504
  have cl26780 := rup26780 P cl26757 cl18687 cl25138 cl16451 cl16454 cl16439 cl16442 cl16475 cl20983 cl16478 cl25110 cl16504 cl24881 cl16466 cl16463
  have cl26781 := rup26781 P cl13550 cl13547 cl24932 cl14532 cl14534 cl13555 cl15771 cl24949 cl16421 cl16424 cl26778 cl16439 cl18696 cl16442 cl26780 cl26760 cl26772
  have cl26782 := rup26782 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl25012 cl18700 cl24849 cl24868 cl13737 cl13739 cl25122 cl13748 cl13751 cl24991 cl25480 cl25201 cl13703 cl13692 cl13782 cl13706 cl13694 cl13784 cl13846
  have cl26783 := rup26783 P cl18686 cl15816 cl24862 cl16421 cl16424 cl15815 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13555 cl16439 cl25138 cl26779 cl26780 cl16442 cl16451 cl15360 cl24853 cl26760 cl16454 cl15362 cl16410 cl16412 cl26782 cl16373 cl24954 cl16376 cl16385 cl16388 cl16438 cl26770 cl16400 cl16397
  have cl26784 := rup26784 P cl26757 cl18687 cl16397 cl16398 cl25110 cl24856 cl16476 cl16463 cl16478 cl16466 cl16504
  have cl26785 := rup26785 P cl18686 cl26757 cl18687 cl20861 cl24859 cl16451 cl16454 cl16385 cl16388 cl26784 cl16400 cl16438 cl16412 cl16410 cl24853 cl25160 cl16475 cl16463 cl16478 cl16466 cl16504
  have cl26786 := rup26786 P cl18681 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl25075 cl25074 cl25187 cl25186 cl25071 cl25070 cl25622 cl25576 cl24972 cl25537 cl25461 cl25418 cl24917 cl25415 cl18682 cl24866 cl15371 cl15374 cl15328 cl24932 cl14532 cl14534 cl24860 cl15536 cl15539 cl16409 cl16410 cl24855 cl24950 cl25199 cl25347 cl15360 cl15525 cl15480 cl15335 cl15362 cl15527 cl15482 cl15338 cl15388 cl15350 cl15347 cl15348 cl25161 cl24969 cl18736 cl18757 cl14442 cl15581 cl16236 cl14444 cl15584 cl14584 cl15634 cl14489 cl15494 cl14486 cl15492 cl25732 cl26763 cl16262 cl16265
  have cl26787 := rup26787 P cl18686 cl16378 cl15328 cl13550 cl13548 cl13802 cl13547 cl13556 cl13555 cl25122 cl13748 cl13751 cl16385 cl16388 cl26785 cl16442 cl16443 cl16444 cl16445 cl16446 cl16440 cl18697 cl18721 cl24991 cl13703 cl13706 cl26771 cl24866 cl15371 cl15374 cl26786 cl16412 cl16438 cl26774 cl16400 cl15362 cl16397 cl15360 cl25118
  have cl26788 := rup26788 P cl18681 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl26761 cl18691 cl16281 cl13550 cl13548 cl13802 cl25122 cl13748 cl13751 cl15815 cl15816 cl15578 cl25012 cl24862 cl18700 cl16421 cl14528 cl24849 cl25169 cl25298 cl16424 cl24868 cl14475 cl14430 cl13737 cl14477 cl14432 cl13739 cl26783 cl15328 cl26787 cl24920 cl24941 cl24954 cl24888 cl25118 cl15336 cl24991 cl15348 cl15360 cl15338 cl13703 cl15350 cl15362 cl13706 cl15388 cl15374 cl15371 cl24866 cl24903 cl13782 cl13692 cl13784 cl13694 cl13846
  have cl26789 := rup26789 P cl25012 cl18700 cl25298 cl14430 cl14432 cl25169 cl14475 cl14477 cl14528 cl15578 cl16378 cl15328 cl13556 cl24903 cl25626 cl15371 cl16421 cl15374 cl16424 cl26774 cl26787 cl16412 cl24846 cl16410 cl25347
  have cl26790 := rup26790 P cl18683 cl25238 cl24878 cl25358 cl25364 cl25368 cl24923 cl25498 cl25526 cl25182 cl25183 cl25371 cl25372 cl25059 cl25047 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl25012 cl18700 cl24849 cl24868 cl13737 cl13739 cl25298 cl14430 cl14432 cl25169 cl14475 cl14477 cl14528 cl15578 cl16378 cl15328 cl25168 cl15782 cl15785 cl26775 cl15726 cl15728 cl26761 cl15737 cl15740 cl26781 cl15773 cl26788 cl15818 cl15880 cl15836 cl18693 cl18736 cl24887 cl13703 cl13706 cl18691 cl16281 cl13550 cl13548 cl13802 cl13556 cl25122 cl13748 cl13751 cl26789 cl13692 cl13694 cl13846 cl13784 cl13782 cl24866 cl24895 cl15371 cl16421 cl15374 cl16424 cl26774 cl26787 cl16412 cl24846 cl16410 cl25347
  have cl26791 := rup26791 P cl26757 cl18687 cl26761 cl18691 cl16281 cl15578 cl25012 cl18700 cl14528 cl25169 cl25298 cl14475 cl14430 cl14477 cl14432 cl26790 cl15362 cl15360 cl24847 cl24891 cl25118 cl25160 cl16475 cl24873 cl24920 cl16463 cl16478 cl24938 cl26787 cl16466 cl16451 cl16424 cl16454 cl16421 cl16504 cl24850 cl16443 cl25099
  have cl26792 := rup26792 P cl18686 cl24855 cl25118 cl16409 cl16397 cl24920 cl16412 cl16400 cl16385 cl16438 cl16388
  have cl26794 := rup26794 P cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl24866 cl24903 cl25543 cl13782 cl13692 cl13737 cl13784 cl13694 cl13739 cl13846
  have cl26795 := rup26795 P cl18683 cl25238 cl24878 cl25358 cl25364 cl25368 cl24923 cl25498 cl25526 cl25182 cl25183 cl25371 cl25372 cl25059 cl25047 cl25122 cl13748 cl13751 cl13550 cl13548 cl13802 cl25168 cl15782 cl15785 cl26775 cl15726 cl15728 cl26761 cl15737 cl15740 cl26781 cl15773 cl26788 cl15818 cl15880 cl15836 cl18693 cl18736 cl24887 cl13703 cl13706 cl26794 cl15371 cl15374 cl18691 cl16281 cl13556 cl15328 cl16378 cl26791 cl24842 cl16421 cl16424 cl26792 cl15360 cl15362 cl26774 cl16412 cl16409 cl16410 cl24901 cl25194 cl25263 cl25052 cl15570 cl14520 cl24960 cl14475 cl24920 cl15572 cl14522 cl14430 cl14477 cl26787 cl14432
  have cl26796 := rup26796 P cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl13550 cl13547 cl24932 cl14532 cl14534 cl13548 cl13802 cl13555 cl25168 cl15782 cl15785 cl25122 cl13748 cl13751 cl24860 cl15536 cl15539 cl26761 cl15737 cl15740 cl26775 cl15726 cl15728 cl26781 cl15773 cl26788 cl15818 cl15880 cl15830 cl15836 cl15827 cl18693 cl15590 cl18736 cl14292 cl24887 cl13703 cl18703 cl13706 cl14247 cl26794 cl26795 cl24850 cl16439 cl18696 cl26780 cl16421 cl16442 cl24853 cl26760 cl26758 cl16424 cl18704 cl15494 cl25194 cl25263 cl15491 cl14520 cl24960 cl14475 cl25006 cl14522 cl14430 cl14477 cl14442 cl14432 cl14444 cl14584 cl14489 cl14486 cl25192 cl26785 cl16376 cl16377 cl16379 cl16373 cl16374 cl26771 cl18730 cl25476 cl25553 cl25729 cl14202 cl14183 cl14228 cl14273 cl14186 cl14231 cl14276 cl14338
  have cl26797 := rup26797 P cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl24887 cl18703 cl14247 cl13703 cl13706 cl14292 cl13802 cl16376 cl16377 cl16379 cl16373 cl16374 cl26771 cl18730 cl25476 cl25553 cl25729 cl14202 cl14183 cl14228 cl14273 cl14186 cl14231 cl14276 cl14338
  have cl26798 := rup26798 P cl25122 cl13748 cl13751 cl13550 cl13548 cl13802 cl26796 cl13458 cl24887 cl13703 cl13706 cl26794 cl24850 cl16421 cl16424 cl15371 cl15374 cl13556 cl13555 cl16439 cl26779 cl26780 cl16442 cl15360 cl24853 cl15362 cl16410 cl16412 cl26797 cl26785 cl26774 cl24954 cl15327
  have cl26799 := rup26799 P cl25122 cl13748 cl13751 cl13550 cl13556 cl13548 cl13802 cl26796 cl13458 cl24887 cl13703 cl13706 cl26794 cl15371 cl24850 cl15374 cl16421 cl16424 cl26798 cl15328 cl16378 cl25021 cl26792 cl16281 cl15360 cl15362 cl26774 cl16412 cl16409 cl16410 cl24901 cl25194 cl25263 cl25052 cl15570 cl14520 cl24960 cl14475 cl24920 cl15572 cl14522 cl14430 cl14477 cl26787 cl14432
  have cl26800 := rup26800 P cl18686 cl26757 cl18687 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl18681 cl16378 cl26792 cl15360 cl15362 cl20861 cl24859 cl16451 cl16454 cl16385 cl16388 cl15328 cl26799 cl25122 cl13748 cl13751 cl24931 cl13502 cl13505 cl24853 cl25052 cl25160 cl25347 cl16475 cl16397 cl16463 cl15335 cl16478 cl16400 cl16466 cl15338 cl16438 cl16504 cl16412 cl16442 cl16443 cl16444 cl16445 cl16409 cl16440 cl18697 cl25598 cl25701 cl25194 cl24991 cl13491 cl13446 cl24913 cl13703 cl13493 cl13448 cl13536 cl13706 cl13538 cl13600 cl13460 cl13458 cl25161 cl15347 cl15350 cl15388 cl15374 cl15371 cl25143 cl26794 cl13794 cl13796
  have cl26801 := rup26801 P cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl25197 cl25554 cl25555 cl16270 cl16307 cl16217 cl16310 cl16220 cl16372
  have cl26802 := rup26802 P cl18686 cl18673 cl25650 cl24971 cl25648 cl25652 cl25646 cl25685 cl25687 cl25728 cl25004 cl25005 cl25082 cl25083 cl24996 cl24997 cl23359 cl24681 cl23361 cl24683 cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl24931 cl13502 cl13505 cl26800 cl18704 cl25194 cl25391 cl13446 cl13448 cl25272 cl13491 cl13493 cl26799 cl24913 cl13536 cl13538 cl13600 cl13460 cl13458 cl24887 cl13703 cl13706 cl13457 cl24927 cl15827 cl15830 cl18758 cl16236 cl16385 cl16388 cl16378 cl16410 cl16412 cl16438 cl16400 cl16398 cl16397 cl25090 cl15737 cl15740 cl25021 cl16281 cl25168 cl15782 cl15785 cl25122 cl13748 cl13751 cl26794 cl13796 cl13801 cl13793 cl26785 cl18728 cl25022 cl16444 cl16445 cl18715 cl18716 cl16327 cl1795 cl1800 cl10627 cl1810 cl10639 cl10636 cl25473 cl15726 cl15728 cl26801 cl15771 cl15773 cl15880 cl15818 cl15816 cl25551 cl25592 cl25590 cl16217 cl16262 cl16307 cl16220 cl16265 cl16310 cl16372
  have cl26803 := rup26803 P cl18686 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl26757 cl18687 cl23359 cl24681 cl23361 cl24683 cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl20861 cl24859 cl16451 cl16454 cl16385 cl16388 cl25090 cl15737 cl15740 cl25021 cl16281 cl16378 cl15328 cl26799 cl25168 cl15782 cl15785 cl24931 cl13502 cl13505 cl26792 cl15360 cl15362 cl26800 cl16410 cl18704 cl16412 cl25194 cl16438 cl24913 cl25272 cl25391 cl16400 cl13536 cl13491 cl13446 cl16397 cl16398 cl13538 cl13493 cl13448 cl24856 cl13600 cl16463 cl13460 cl16466 cl13457 cl13458 cl24927 cl18758 cl15827 cl16236 cl15830 cl26802 cl15371 cl15374 cl26773 cl18728 cl25022 cl25348 cl16327 cl16476 cl16478 cl16504 cl16444 cl16445 cl18760 cl18761 cl26801 cl1795 cl1800 cl15771 cl18690 cl10627 cl1810 cl15773 cl24864 cl10639 cl15726 cl10636 cl15728 cl15880 cl15818 cl15816 cl25631 cl25670 cl25700 cl16217 cl16262 cl16307 cl16220 cl16265 cl16310 cl16372
  have cl26804 := rup26804 P cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl26799 cl25168 cl15782 cl15785 cl24931 cl13502 cl13505 cl24862 cl24895 cl24949 cl25020 cl25375 cl25629 cl15816 cl18707 cl15771 cl15726 cl25272 cl13446 cl15818 cl13544 cl15773 cl15728 cl13491 cl13448 cl15880 cl13493 cl15830 cl13600 cl15827 cl13460 cl24927 cl13457
  have cl26805 := rup26805 P cl23845 cl24691 cl23843 cl24689 cl18678 cl25212 cl24877 cl25331 cl25333 cl25541 cl25615 cl25614 cl25625 cl25306 cl25307 cl25425 cl25426 cl25174 cl25175 cl24370 cl24823 cl18683 cl25238 cl24878 cl25358 cl25364 cl25368 cl24923 cl25498 cl25526 cl25182 cl25183 cl25371 cl25372 cl18686 cl18687 cl26757 cl25059 cl25047 cl18681 cl18673 cl25650 cl24971 cl25648 cl25652 cl25646 cl25685 cl25687 cl25728 cl25004 cl25005 cl25082 cl25083 cl24996 cl24997 cl24113 cl23769 cl23847 cl23849 cl24490 cl24492 cl25090 cl15737 cl15740 cl26804 cl16421 cl16424 cl26803 cl24931 cl13502 cl13505 cl25577 cl25391 cl13446 cl13448 cl24913 cl13536 cl13538 cl26799 cl25272 cl13491 cl13493 cl13600 cl13460 cl13457 cl15328 cl16378 cl26792 cl15360 cl15362 cl24941 cl15336 cl15338 cl24920 cl24888 cl15348 cl15350 cl15388 cl15374 cl15371 cl25168 cl15782 cl15785 cl25021 cl16281 cl13458 cl18758 cl16236 cl25011 cl25122 cl13748 cl13751 cl24954 cl24991 cl13703 cl13706 cl26794 cl13796 cl13793 cl25022 cl16327 cl25403 cl16476 cl16478 cl24982 cl16464 cl16466 cl24846 cl25347 cl16410 cl16412 cl24874 cl16398 cl16400 cl16438 cl16388 cl16386 cl24859 cl16451 cl16454 cl16504 cl16445 cl26801 cl15771 cl15773 cl24927 cl15827 cl15830 cl18690 cl24864 cl15726 cl15728 cl15880 cl15818 cl15816 cl25453 cl6652 cl4411 cl24980 cl14732 cl14735 cl24865 cl14766 cl14768 cl24843 cl25091 cl14676 cl14678 cl24939 cl14721 cl14723 cl24885 cl14778 cl14780 cl14830 cl14690 cl14687 cl18718 cl25308 cl8500 cl12640 cl18714 cl4900 cl10753 cl18717 cl4905 cl4915 cl10765 cl10762 cl16310 cl16316 cl16307 cl25664 cl25636 cl25634 cl4929 cl4924 cl4939 cl9550 cl9562 cl9559
  have cl26806 := rup26806 P cl18681 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl18686 cl26757 cl18687 cl23843 cl24689 cl23845 cl24691 cl25047 cl25059 cl25372 cl25371 cl25183 cl25182 cl25526 cl25498 cl24923 cl25368 cl25364 cl25358 cl24878 cl25238 cl18683 cl24113 cl23769 cl25043 cl25117 cl25149 cl25346 cl25039 cl25055 cl25409 cl25232 cl25036 cl25226 cl25121 cl24945 cl24958 cl24900 cl18685 cl26799 cl25168 cl15782 cl15785 cl25122 cl13748 cl13751 cl24931 cl13502 cl13505 cl15328 cl16378 cl25021 cl25090 cl16281 cl15737 cl15740 cl26804 cl16421 cl16424 cl26792 cl26803 cl15360 cl24846 cl24920 cl24941 cl24954 cl25011 cl25403 cl25577 cl15362 cl25347 cl24888 cl15336 cl24991 cl16476 cl24913 cl25272 cl25391 cl16410 cl15348 cl15338 cl13703 cl16478 cl13536 cl13491 cl13446 cl16412 cl15350 cl13706 cl13538 cl13493 cl13448 cl15388 cl13600 cl15374 cl13460 cl15371 cl13457 cl13458 cl26794 cl24927 cl18758 cl24982 cl13796 cl15827 cl16236 cl16464 cl24874 cl13793 cl15830 cl16466 cl16398 cl25022 cl16400 cl16327 cl16438 cl16388 cl16386 cl24859 cl16451 cl16454 cl16504 cl16445 cl18714 cl18717 cl26801 cl4900 cl4905 cl15771 cl18690 cl10753 cl4915 cl15773 cl24864 cl10765 cl15726 cl10762 cl15728 cl15880 cl15818 cl15816 cl25453 cl6652 cl4411 cl25594 cl16217 cl16220 cl26805 cl16372 cl16265 cl16270 cl16262 cl25630
  have cl26807 := rup26807 P cl26757 cl18687 cl26806 cl25138 cl16451 cl16454 cl16439 cl16442 cl25403 cl24982 cl16476 cl16464 cl16478 cl16466 cl16504
  have cl26808 := rup26808 P cl25175 cl25174 cl25426 cl25425 cl25307 cl25306 cl25625 cl25614 cl25615 cl25541 cl25333 cl25331 cl24877 cl25212 cl18678 cl25122 cl13748 cl13751 cl24980 cl14732 cl14735 cl24843 cl24865 cl26794 cl24939 cl25091 cl14766 cl13796 cl14721 cl14676 cl14768 cl13793 cl14723 cl14678 cl24885 cl14830 cl14778 cl14780
  have cl26809 := rup26809 P cl25283 cl25412 cl25398 cl25522 cl25252 cl25251 cl25619 cl25618 cl25581 cl25329 cl25311 cl25271 cl24909 cl24912 cl18679 cl24959 cl14986 cl15031 cl24875 cl25295 cl14974 cl14921 cl15076 cl14924
  have cl26810 := rup26810 P cl18686 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl18681 cl23359 cl24681 cl23361 cl24683 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl25175 cl25174 cl25426 cl25425 cl25307 cl25306 cl25625 cl25614 cl25615 cl25541 cl25333 cl25331 cl24877 cl25212 cl18678 cl25283 cl25412 cl25398 cl25522 cl25252 cl25251 cl25619 cl25618 cl25581 cl25329 cl25311 cl25271 cl24909 cl24912 cl18679 cl25153 cl25351 cl25338 cl25494 cl25067 cl25066 cl25529 cl25458 cl24964 cl25361 cl25289 cl25017 cl24910 cl24948 cl18684 cl26807 cl16385 cl16388 cl24935 cl14442 cl14444 cl26806 cl26779 cl15360 cl15362 cl26799 cl25122 cl13748 cl13751 cl24980 cl14732 cl14735 cl24931 cl13502 cl13505 cl24860 cl18695 cl16081 cl25134 cl16036 cl24959 cl14986 cl15031 cl24856 cl24857 cl24881 cl25160 cl16398 cl15348 cl25421 cl25465 cl25500 cl16410 cl16400 cl15350 cl14520 cl24913 cl25272 cl25391 cl14475 cl14430 cl16412 cl14522 cl13536 cl13491 cl13446 cl14477 cl14432 cl16438 cl13538 cl13493 cl13448 cl16376 cl16377 cl13600 cl16373 cl16374 cl13460 cl15327 cl24965 cl24991 cl13458 cl14247 cl13703 cl14292 cl26797 cl13706 cl24925 cl14532 cl18719 cl14534 cl14934 cl14584 cl14936 cl14489 cl14486 cl18720 cl18762 cl14688 cl15984 cl14690 cl15986 cl26808 cl15371 cl15374 cl15388 cl15338 cl15335 cl15336 cl18715 cl18716 cl24896 cl1795 cl1800 cl13793 cl10627 cl1810 cl13796 cl10639 cl26771 cl10636 cl25201 cl25582 cl25672 cl25740 cl25475 cl25552 cl14765 cl15011 cl16061 cl14273 cl14183 cl14228 cl14768 cl15014 cl16064 cl14276 cl14186 cl14231 cl14338 cl14198 cl14195 cl24870 cl14778 cl14780 cl26809 cl14676 cl14678 cl14830 cl14723 cl14721 cl14974 cl25420 cl15076 cl16016 cl14924 cl16019 cl14922 cl16126 cl25079 cl15974 cl15971
  have cl26811 := rup26811 P cl18673 cl25650 cl24971 cl25648 cl25652 cl25646 cl25685 cl25687 cl25728 cl25004 cl25005 cl25082 cl25083 cl24996 cl24997 cl18686 cl24931 cl13502 cl13505 cl16475 cl24853 cl18704 cl25194 cl25391 cl13446 cl13448 cl24913 cl13536 cl13538 cl26799 cl25272 cl13491 cl13493 cl13600 cl13460 cl13458 cl16410 cl16412 cl16476 cl26806 cl25122 cl13748 cl13751 cl24860 cl15536 cl15539 cl24925 cl25008 cl26797 cl15581 cl16438 cl15584 cl16400 cl26758 cl16397 cl15500 cl18713
  have cl26812 := rup26812 P cl25153 cl25351 cl25338 cl25494 cl25067 cl25066 cl25529 cl25458 cl24964 cl25361 cl25289 cl25017 cl24910 cl24948 cl18684 cl25283 cl25412 cl25398 cl25522 cl25252 cl25251 cl25619 cl25618 cl25581 cl25329 cl25311 cl25271 cl24909 cl24912 cl18679 cl24860 cl18695 cl16081 cl25134 cl16036 cl24959 cl14986 cl15031 cl14974 cl24939 cl25420 cl25334 cl25390 cl16016 cl15011 cl16061 cl16019 cl15014 cl16064 cl16126 cl15076 cl15974 cl14924 cl15971 cl14922 cl25079
  have cl26813 := rup26813 P cl25153 cl25351 cl25338 cl25494 cl25067 cl25066 cl25529 cl25458 cl24964 cl25361 cl25289 cl25017 cl24910 cl24948 cl18684 cl24860 cl18695 cl16081 cl25134 cl16036 cl25079 cl25195 cl15971 cl24905 cl16016 cl15974 cl16061 cl16019 cl16064 cl16126
  have cl26814 := rup26814 P cl24478 cl23363 cl18670 cl25293 cl9424 cl1819 cl25490 cl25491 cl25486 cl25600 cl13205 cl13193 cl13158 cl13173 cl13208 cl13196 cl13160 cl13222
  have cl26815 := rup26815 P cl18673 cl25650 cl24971 cl25648 cl25652 cl25646 cl25685 cl25687 cl25728 cl25004 cl25005 cl25082 cl25083 cl24996 cl24997 cl18686 cl18681 cl24478 cl23363 cl24976 cl25051 cl25041 cl25223 cl24974 cl24986 cl25643 cl25514 cl25489 cl25451 cl25449 cl25214 cl25035 cl25216 cl18676 cl24931 cl13502 cl13505 cl18704 cl25194 cl25391 cl13446 cl13448 cl24913 cl13536 cl13538 cl26799 cl25272 cl13491 cl13493 cl13600 cl13460 cl13458 cl24887 cl13703 cl13706 cl14688 cl14690 cl26808 cl15371 cl15374 cl18703 cl14247 cl14292 cl25286 cl15335 cl15338 cl16410 cl16412 cl26806 cl26779 cl15360 cl15362 cl25122 cl13748 cl13751 cl14777 cl14778 cl24885 cl13793 cl13796 cl26814 cl16397 cl16400 cl16438 cl16376 cl16377 cl16380 cl16373 cl16374 cl24870 cl15327 cl26771 cl14195 cl15388 cl25729 cl14198 cl15350 cl14273 cl15347 cl14276 cl25240 cl9424 cl1819 cl25503 cl25504 cl14228 cl14183 cl14231 cl14186 cl14338
  have cl26816 := rup26816 P cl18681 cl23363 cl24478 cl24887 cl13703 cl13706 cl26806 cl18720 cl14688 cl14690 cl26808 cl15371 cl15374 cl25286 cl15335 cl15338 cl26779 cl15360 cl15362 cl25122 cl13748 cl13751 cl16376 cl16377 cl16373 cl16374 cl25266 cl15327 cl26771 cl15388 cl13796 cl15350 cl13793 cl15347 cl25154 cl25240 cl1819 cl9424
  have cl26817 := rup26817 P cl18673 cl25650 cl24971 cl25648 cl25652 cl25646 cl25685 cl25687 cl25728 cl25004 cl25005 cl25082 cl25083 cl24996 cl24997 cl25153 cl25351 cl25338 cl25494 cl25067 cl25066 cl25529 cl25458 cl24964 cl25361 cl25289 cl25017 cl24910 cl24948 cl18684 cl25175 cl25174 cl25426 cl25425 cl25307 cl25306 cl25625 cl25614 cl25615 cl25541 cl25333 cl25331 cl24877 cl25212 cl18678 cl18686 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl24931 cl13502 cl13505 cl18704 cl25194 cl25391 cl13446 cl13448 cl24913 cl13536 cl13538 cl26799 cl25272 cl13491 cl13493 cl13600 cl13460 cl13458 cl26806 cl18762 cl15984 cl15986 cl18720 cl14688 cl14690 cl24887 cl13703 cl13706 cl16410 cl16412 cl16385 cl16388 cl16439 cl16442 cl25122 cl13748 cl13751 cl24980 cl14732 cl14735 cl24860 cl18695 cl16081 cl25134 cl16036 cl14966 cl14967 cl25078 cl16016 cl24841 cl16019 cl16061 cl16064 cl16126 cl15974 cl15971 cl15972 cl24902 cl13182 cl13184 cl26815 cl14780 cl14830 cl14768 cl14765 cl24849 cl24868 cl13737 cl13739 cl26816 cl26785 cl16438 cl13801 cl16400 cl16397 cl25692 cl25583 cl13692 cl13782 cl13694 cl13784 cl13846
  have cl26818 := rup26818 P cl26757 cl18687 cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl25248 cl25247 cl25303 cl25302 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl25283 cl25412 cl25398 cl25522 cl25252 cl25251 cl25619 cl25618 cl25581 cl25329 cl25311 cl25271 cl24909 cl24912 cl18679 cl18686 cl24978 cl24990 cl25179 cl25178 cl25087 cl25086 cl25682 cl25608 cl25606 cl25604 cl25572 cl25516 cl24922 cl25518 cl18674 cl25153 cl25351 cl25338 cl25494 cl25067 cl25066 cl25529 cl25458 cl24964 cl25361 cl25289 cl25017 cl24910 cl24948 cl18684 cl26807 cl16385 cl16388 cl24935 cl14442 cl14444 cl26806 cl25138 cl16451 cl16454 cl16439 cl16442 cl26799 cl25122 cl13748 cl13751 cl24931 cl13502 cl13505 cl24860 cl18695 cl16081 cl25134 cl16036 cl24959 cl14986 cl15031 cl26810 cl16463 cl16466 cl16504 cl16478 cl16475 cl16476 cl24853 cl16410 cl18704 cl16412 cl25194 cl25263 cl14520 cl24913 cl24960 cl25272 cl25391 cl14475 cl14522 cl13536 cl14430 cl13491 cl13446 cl14477 cl13538 cl14432 cl13493 cl13448 cl13600 cl13460 cl13458 cl24887 cl13703 cl13706 cl26811 cl14532 cl18719 cl14534 cl14934 cl14584 cl14936 cl14489 cl14486 cl18762 cl15984 cl15986 cl26812 cl14721 cl24875 cl14723 cl14676 cl14678 cl26813 cl14922 cl14924 cl26817 cl14969 cl15076 cl15014 cl15011 cl25334 cl25582 cl26816 cl13782 cl24848 cl26785 cl16438 cl13784 cl13737 cl13801 cl16400 cl13739 cl16397 cl13846 cl13694 cl13692 cl25691 cl25692 cl16016 cl24841 cl15971 cl16019 cl16061 cl15974 cl16064 cl16126
  have cl26819 := rup26819 P cl18686 cl26818 cl16379 cl15329 cl26807 cl16385 cl16388 cl26806 cl26779 cl15360 cl15362 cl16475 cl16476 cl24853 cl25286 cl16410 cl16412 cl26774 cl16438 cl18728 cl16400 cl16397
  have cl26820 := rup26820 P cl18686 cl24856 cl25160 cl16398 cl16410 cl16400 cl16412 cl16438
  have cl26821 := rup26821 P cl26757 cl18687 cl18686 cl26806 cl25138 cl16451 cl16454 cl16439 cl16442 cl25122 cl13748 cl13751 cl26807 cl16385 cl16388 cl26818 cl16379 cl26785 cl13801 cl26820 cl16463 cl16466 cl16504 cl16478 cl16475 cl16476 cl26811 cl26819 cl24853 cl14532 cl15374 cl16410 cl14534 cl15371 cl16412 cl26794 cl16438 cl13706 cl16400 cl13703 cl16397 cl24887 cl25155 cl13458 cl26760
  have cl26822 := rup26822 P cl24997 cl24996 cl25083 cl25082 cl25005 cl25004 cl25728 cl25687 cl25685 cl25646 cl25652 cl25648 cl24971 cl25650 cl18673 cl26799 cl24931 cl13502 cl13505 cl24913 cl25272 cl25391 cl13536 cl13491 cl13446 cl13538 cl13493 cl13448 cl13600
  have cl26823 := rup26823 P cl26757 cl18687 cl25138 cl16451 cl16454 cl16439 cl16442 cl25194 cl25421 cl18704 cl24881 cl24853 cl16463 cl16475 cl16466 cl16478 cl16504
  have cl26824 := rup26824 P cl26822 cl13460 cl13457 cl13458 cl26821 cl24887 cl16424 cl13703 cl16421 cl13706 cl24850 cl26804 cl26808 cl15740 cl14690 cl15737 cl14688 cl25009
  have cl26825 := rup26825 P cl26806 cl26823 cl26824
  have cl26826 := rup26826 P cl26825 cl14487
  have cl26827 := rup26827 P cl26825 cl24844
  have cl26828 := rup26828 P cl26825 cl24914
  have cl26830 := rup26830 P cl26826 cl14489
  have cl26831 := rup26831 P cl26827 cl14532
  have cl26833 := rup26833 P cl26828 cl14442
  have cl26835 := rup26835 P cl26831 cl14534
  have cl26836 := rup26836 P cl26833 cl14444
  have cl26837 := rup26837 P cl25248 cl25247 cl26836 cl25303 cl25302 cl26835 cl26830 cl25256 cl25255 cl25690 cl25659 cl25656 cl25655 cl25447 cl25395 cl24916 cl25393 cl18677 cl14520 cl24879 cl24960 cl14522 cl14475 cl14430 cl14477 cl14432 cl14584
  have cl26839 := rup26839 P cl26837 cl25194
  have cl26840 := rup26840 P cl26837 cl25375
  have cl26841 := rup26841 P cl26837 cl25421
  have cl26842 := rup26842 P cl26837 cl26823
  have cl26843 := rup26843 P cl26839 cl16409
  have cl26845 := rup26845 P cl26840 cl16421
  have cl26847 := rup26847 P cl26841 cl16397
  have cl26851 := rup26851 P cl26841 cl24920
  have cl26853 := rup26853 P cl26842 cl16378
  have cl26854 := rup26854 P cl26843 cl16412
  have cl26856 := rup26856 P cl26845 cl16424
  have cl26857 := rup26857 P cl26847 cl16400
  have cl26860 := rup26860 P cl26851 cl16385
  have cl26862 := rup26862 P cl26854 cl18686 cl26856 cl26853 cl26857 cl16438
  have cl26869 := rup26869 P cl26862 cl26860 cl16388
  exact cl26869
end E827Hard.M34293612544
