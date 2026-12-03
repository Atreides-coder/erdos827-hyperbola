module

public import Proof.HardRaw34327166976
public import Proof.HardSAT34327166976
public import Proof.HardFarkas3432716697600

@[expose] public section

namespace E827Hard.M34327166976
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem valid16667 (v : Vars) : C16667 (valuation v) := by
  intro h0 h1
  exact (h0.1) h1
theorem valid16670 (v : Vars) : C16670 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16684 (v : Vars) : C16684 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact Or.elim h0 (fun pos => h1 (pos)) (fun e1 => Or.elim e1 (fun pos => h2 (pos)) (fun e2 => Or.elim e2 (fun pos => h3 (pos)) (fun e3 => Or.elim e3 (fun pos => h4 (pos)) (fun e4 => h5 (e4)))))
theorem valid16703 (v : Vars) (inp : ∀ i, Input v i) : C16703 (valuation v) := by
  intro h0
  exact h0 (input18 v (inp 18))
theorem valid16721 (v : Vars) (inp : ∀ i, Input v i) : C16721 (valuation v) := by
  intro h0
  exact h0 (input36 v (inp 36))
theorem valid16742 (v : Vars) (inp : ∀ i, Input v i) : C16742 (valuation v) := by
  intro h0
  exact h0 (input57 v (inp 57))
theorem valid16743 (v : Vars) (inp : ∀ i, Input v i) : C16743 (valuation v) := by
  intro h0
  exact h0 (input58 v (inp 58))
theorem valid16745 (v : Vars) (inp : ∀ i, Input v i) : C16745 (valuation v) := by
  intro h0
  exact h0 (input60 v (inp 60))
theorem valid16747 (v : Vars) (inp : ∀ i, Input v i) : C16747 (valuation v) := by
  intro h0
  exact h0 (input62 v (inp 62))
theorem valid16763 (v : Vars) (inp : ∀ i, Input v i) : C16763 (valuation v) := by
  intro h0
  exact h0 (input78 v (inp 78))
theorem valid16764 (v : Vars) (inp : ∀ i, Input v i) : C16764 (valuation v) := by
  intro h0
  exact h0 (input79 v (inp 79))
theorem valid16765 (v : Vars) (inp : ∀ i, Input v i) : C16765 (valuation v) := by
  intro h0
  exact h0 (input80 v (inp 80))
theorem valid16766 (v : Vars) (inp : ∀ i, Input v i) : C16766 (valuation v) := by
  intro h0
  exact h0 (input81 v (inp 81))
theorem valid16783 (v : Vars) (inp : ∀ i, Input v i) : C16783 (valuation v) := by
  intro h0
  exact h0 (input98 v (inp 98))
theorem valid16796 (v : Vars) (inp : ∀ i, Input v i) : C16796 (valuation v) := by
  intro h0
  exact h0 (input111 v (inp 111))
theorem valid16801 (v : Vars) (inp : ∀ i, Input v i) : C16801 (valuation v) := by
  intro h0
  exact h0 (input116 v (inp 116))
theorem valid16802 (v : Vars) (inp : ∀ i, Input v i) : C16802 (valuation v) := by
  intro h0
  exact h0 (input117 v (inp 117))
theorem valid16813 (v : Vars) (inp : ∀ i, Input v i) : C16813 (valuation v) := by
  intro h0
  exact h0 (input128 v (inp 128))
theorem valid16818 (v : Vars) (inp : ∀ i, Input v i) : C16818 (valuation v) := by
  intro h0
  exact h0 (input133 v (inp 133))
theorem valid16819 (v : Vars) (inp : ∀ i, Input v i) : C16819 (valuation v) := by
  intro h0
  exact h0 (input134 v (inp 134))
theorem valid16860 (v : Vars) (inp : ∀ i, Input v i) : C16860 (valuation v) := by
  intro h0
  exact h0 (input175 v (inp 175))
theorem valid16864 (v : Vars) (inp : ∀ i, Input v i) : C16864 (valuation v) := by
  intro h0
  exact h0 (input179 v (inp 179))
theorem valid16865 (v : Vars) (inp : ∀ i, Input v i) : C16865 (valuation v) := by
  intro h0
  exact h0 (input180 v (inp 180))
theorem valid16881 (v : Vars) (inp : ∀ i, Input v i) : C16881 (valuation v) := by
  intro h0
  exact h0 (input196 v (inp 196))
theorem valid16897 (v : Vars) (inp : ∀ i, Input v i) : C16897 (valuation v) := by
  intro h0
  exact h0 (input212 v (inp 212))
theorem valid16915 (v : Vars) (inp : ∀ i, Input v i) : C16915 (valuation v) := by
  intro h0
  exact h0 (input230 v (inp 230))
theorem valid16926 (v : Vars) (inp : ∀ i, Input v i) : C16926 (valuation v) := by
  intro h0
  exact h0 (input241 v (inp 241))
theorem valid16931 (v : Vars) (inp : ∀ i, Input v i) : C16931 (valuation v) := by
  intro h0
  exact h0 (input246 v (inp 246))
theorem valid16932 (v : Vars) (inp : ∀ i, Input v i) : C16932 (valuation v) := by
  intro h0
  exact h0 (input247 v (inp 247))
theorem valid17042 (v : Vars) (inp : ∀ i, Input v i) : C17042 (valuation v) := by
  intro h0
  exact h0 (input357 v (inp 357))
theorem valid17055 (v : Vars) (inp : ∀ i, Input v i) : C17055 (valuation v) := by
  intro h0
  exact h0 (input370 v (inp 370))
theorem valid17089 (v : Vars) (inp : ∀ i, Input v i) : C17089 (valuation v) := by
  intro h0
  exact h0 (input404 v (inp 404))
theorem valid17114 (v : Vars) (inp : ∀ i, Input v i) : C17114 (valuation v) := by
  intro h0
  exact h0 (input429 v (inp 429))
theorem valid17150 (v : Vars) (inp : ∀ i, Input v i) : C17150 (valuation v) := by
  intro h0
  exact h0 (input465 v (inp 465))
theorem valid17155 (v : Vars) (inp : ∀ i, Input v i) : C17155 (valuation v) := by
  intro h0
  exact h0 (input470 v (inp 470))
theorem valid17195 (v : Vars) (inp : ∀ i, Input v i) : C17195 (valuation v) := by
  intro h0
  exact h0 (input510 v (inp 510))
theorem valid17200 (v : Vars) (inp : ∀ i, Input v i) : C17200 (valuation v) := by
  intro h0
  exact h0 (input515 v (inp 515))
theorem valid17204 (v : Vars) (inp : ∀ i, Input v i) : C17204 (valuation v) := by
  intro h0
  exact h0 (input519 v (inp 519))
theorem valid17207 (v : Vars) (inp : ∀ i, Input v i) : C17207 (valuation v) := by
  intro h0
  exact h0 (input522 v (inp 522))
theorem valid17321 (v : Vars) (inp : ∀ i, Input v i) : C17321 (valuation v) := by
  intro h0
  exact h0 (input636 v (inp 636))
theorem valid17326 (v : Vars) (inp : ∀ i, Input v i) : C17326 (valuation v) := by
  intro h0
  exact h0 (input641 v (inp 641))
theorem valid17330 (v : Vars) (inp : ∀ i, Input v i) : C17330 (valuation v) := by
  intro h0
  exact h0 (input645 v (inp 645))
theorem valid17335 (v : Vars) (inp : ∀ i, Input v i) : C17335 (valuation v) := by
  intro h0
  exact h0 (input650 v (inp 650))
theorem valid17519 (v : Vars) (inp : ∀ i, Input v i) : C17519 (valuation v) := by
  intro h0
  exact h0 (input834 v (inp 834))
theorem valid17522 (v : Vars) (inp : ∀ i, Input v i) : C17522 (valuation v) := by
  intro h0
  exact h0 (input837 v (inp 837))
theorem valid17524 (v : Vars) (inp : ∀ i, Input v i) : C17524 (valuation v) := by
  intro h0
  exact h0 (input839 v (inp 839))
theorem valid17585 (v : Vars) (inp : ∀ i, Input v i) : C17585 (valuation v) := by
  intro h0
  exact h0 (input900 v (inp 900))
theorem valid17587 (v : Vars) (inp : ∀ i, Input v i) : C17587 (valuation v) := by
  intro h0
  exact h0 (input902 v (inp 902))
theorem valid17631 (v : Vars) (inp : ∀ i, Input v i) : C17631 (valuation v) := by
  intro h0
  exact h0 (input946 v (inp 946))
theorem valid17635 (v : Vars) (inp : ∀ i, Input v i) : C17635 (valuation v) := by
  intro h0
  exact h0 (input950 v (inp 950))
theorem valid17651 (v : Vars) (inp : ∀ i, Input v i) : C17651 (valuation v) := by
  intro h0
  exact h0 (input966 v (inp 966))
theorem valid17652 (v : Vars) (inp : ∀ i, Input v i) : C17652 (valuation v) := by
  intro h0
  exact h0 (input967 v (inp 967))
theorem valid17660 (v : Vars) (inp : ∀ i, Input v i) : C17660 (valuation v) := by
  intro h0
  exact h0 (input975 v (inp 975))
theorem valid17661 (v : Vars) (inp : ∀ i, Input v i) : C17661 (valuation v) := by
  intro h0
  exact h0 (input976 v (inp 976))
theorem valid17827 (v : Vars) (inp : ∀ i, Input v i) : C17827 (valuation v) := by
  intro h0
  exact h0 (input1142 v (inp 1142))
theorem valid18057 (v : Vars) (inp : ∀ i, Input v i) : C18057 (valuation v) := by
  intro h0
  exact h0 (input1372 v (inp 1372))
theorem valid18058 (v : Vars) (inp : ∀ i, Input v i) : C18058 (valuation v) := by
  intro h0
  exact h0 (input1373 v (inp 1373))
theorem valid18331 (v : Vars) (inp : ∀ i, Input v i) : C18331 (valuation v) := by
  intro h0
  exact h0 (input1646 v (inp 1646))
theorem valid18421 (v : Vars) (inp : ∀ i, Input v i) : C18421 (valuation v) := by
  intro h0
  exact h0 (input1736 v (inp 1736))
theorem valid18422 (v : Vars) (inp : ∀ i, Input v i) : C18422 (valuation v) := by
  intro h0
  exact h0 (input1737 v (inp 1737))
theorem valid18519 (v : Vars) (inp : ∀ i, Input v i) : C18519 (valuation v) := by
  intro h0
  exact h0 (input1834 v (inp 1834))
theorem valid18541 (v : Vars) (inp : ∀ i, Input v i) : C18541 (valuation v) := by
  intro h0
  exact h0 (input1856 v (inp 1856))
theorem valid18705 (v : Vars) (inp : ∀ i, Input v i) : C18705 (valuation v) := by
  intro h0
  exact h0 (input2020 v (inp 2020))
theorem valid18706 (v : Vars) (inp : ∀ i, Input v i) : C18706 (valuation v) := by
  intro h0
  exact h0 (input2021 v (inp 2021))
theorem valid18847 (v : Vars) (inp : ∀ i, Input v i) : C18847 (valuation v) := by
  intro h0
  exact h0 (input2162 v (inp 2162))
theorem valid18848 (v : Vars) (inp : ∀ i, Input v i) : C18848 (valuation v) := by
  intro h0
  exact h0 (input2163 v (inp 2163))
theorem valid18849 (v : Vars) (inp : ∀ i, Input v i) : C18849 (valuation v) := by
  intro h0
  exact h0 (input2164 v (inp 2164))
theorem valid18850 (v : Vars) (inp : ∀ i, Input v i) : C18850 (valuation v) := by
  intro h0
  exact h0 (input2165 v (inp 2165))
theorem valid18852 (v : Vars) (inp : ∀ i, Input v i) : C18852 (valuation v) := by
  intro h0
  exact h0 (input2167 v (inp 2167))
theorem valid18853 (v : Vars) (inp : ∀ i, Input v i) : C18853 (valuation v) := by
  intro h0
  exact h0 (input2168 v (inp 2168))
theorem valid18854 (v : Vars) (inp : ∀ i, Input v i) : C18854 (valuation v) := by
  intro h0
  exact h0 (input2169 v (inp 2169))
theorem valid18857 (v : Vars) (inp : ∀ i, Input v i) : C18857 (valuation v) := by
  intro h0
  exact h0 (input2172 v (inp 2172))
theorem valid18858 (v : Vars) (inp : ∀ i, Input v i) : C18858 (valuation v) := by
  intro h0
  exact h0 (input2173 v (inp 2173))
theorem valid18859 (v : Vars) (inp : ∀ i, Input v i) : C18859 (valuation v) := by
  intro h0
  exact h0 (input2174 v (inp 2174))
theorem valid18861 (v : Vars) (inp : ∀ i, Input v i) : C18861 (valuation v) := by
  intro h0
  exact h0 (input2176 v (inp 2176))
theorem valid18866 (v : Vars) (inp : ∀ i, Input v i) : C18866 (valuation v) := by
  intro h0
  exact h0 (input2181 v (inp 2181))
theorem valid18867 (v : Vars) (inp : ∀ i, Input v i) : C18867 (valuation v) := by
  intro h0
  exact h0 (input2182 v (inp 2182))
theorem valid18868 (v : Vars) : C18868 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict0 v h0 h1
theorem valid18870 (v : Vars) : C18870 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict2 v h0 h1
theorem valid18871 (v : Vars) : C18871 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict3 v h0 h1
theorem valid18873 (v : Vars) : C18873 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict5 v h0 h1
theorem valid18874 (v : Vars) : C18874 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict6 v h0 h1
theorem valid18875 (v : Vars) : C18875 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict7 v h0 h1
theorem valid18876 (v : Vars) : C18876 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict8 v h0 h1
theorem valid18877 (v : Vars) : C18877 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict9 v h0 h1
theorem valid18878 (v : Vars) : C18878 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict10 v h0 h1
theorem valid18883 (v : Vars) : C18883 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict15 v h0 h1
theorem valid18886 (v : Vars) : C18886 (valuation v) := by
  intro h0 h1
  exact E827Upper.Hard34327166976.conflict18 v h0 h1
theorem valid18888 (v : Vars) : C18888 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict20 v h0 h1 (le_of_not_gt h2)
theorem valid18889 (v : Vars) : C18889 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict21 v h0 h1 h2
theorem valid18891 (v : Vars) : C18891 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict23 v h0 h1 (le_of_not_gt h2)
theorem valid18892 (v : Vars) : C18892 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict24 v h0 h1 (le_of_not_gt h2)
theorem valid18894 (v : Vars) : C18894 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict26 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18895 (v : Vars) : C18895 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict27 v h0 h1 (le_of_not_gt h2)
theorem valid18897 (v : Vars) : C18897 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict29 v h0 h1 (le_of_not_gt h2)
theorem valid18901 (v : Vars) : C18901 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict33 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18904 (v : Vars) : C18904 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict36 v h0 h1 (le_of_not_gt h2)
theorem valid18905 (v : Vars) : C18905 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict37 v h0 h1 (le_of_not_gt h2)
theorem valid18908 (v : Vars) : C18908 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict40 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18909 (v : Vars) : C18909 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict41 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18910 (v : Vars) : C18910 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict42 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18911 (v : Vars) : C18911 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict43 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18912 (v : Vars) : C18912 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict44 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18913 (v : Vars) : C18913 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict45 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18914 (v : Vars) : C18914 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict46 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18915 (v : Vars) : C18915 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict47 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18916 (v : Vars) : C18916 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict48 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18917 (v : Vars) : C18917 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict49 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18919 (v : Vars) : C18919 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict51 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid18920 (v : Vars) : C18920 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34327166976.conflict52 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
end E827Hard.M34327166976
