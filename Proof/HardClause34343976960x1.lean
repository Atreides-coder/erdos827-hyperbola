module

public import Proof.HardRaw34343976960
public import Proof.HardSAT34343976960
public import Proof.HardFarkas3434397696000

@[expose] public section

namespace E827Hard.M34343976960
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
theorem valid16580 (v : Vars) : C16580 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16589 (v : Vars) : C16589 (valuation v) := by
  intro h0 h1
  exact (h0.1) h1
theorem valid16592 (v : Vars) : C16592 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16602 (v : Vars) : C16602 (valuation v) := by
  intro h0 h1
  exact (h0.2) h1
theorem valid16604 (v : Vars) : C16604 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16615 (v : Vars) : C16615 (valuation v) := by
  intro h0 h1
  exact h1 (h0.2.2.1)
theorem valid16622 (v : Vars) : C16622 (valuation v) := by
  intro h0 h1
  exact (h0.1) h1
theorem valid16625 (v : Vars) : C16625 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16642 (v : Vars) : C16642 (valuation v) := by
  intro h0 h1
  exact h1 (h0.2.2.2.2.2.1)
theorem valid16650 (v : Vars) : C16650 (valuation v) := by
  intro h0 h1
  exact h1 (h0.2.1)
theorem valid16660 (v : Vars) : C16660 (valuation v) := by
  intro h0 h1
  exact h1 (h0.2.2.1)
theorem valid16667 (v : Vars) : C16667 (valuation v) := by
  intro h0 h1
  exact (h0.1) h1
theorem valid16670 (v : Vars) : C16670 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16679 (v : Vars) : C16679 (valuation v) := by
  intro h0 h1
  exact (h0.1) h1
theorem valid16682 (v : Vars) : C16682 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16692 (v : Vars) : C16692 (valuation v) := by
  intro h0 h1
  exact (h0.2) h1
theorem valid16694 (v : Vars) : C16694 (valuation v) := by
  intro h0 h1
  exact h1 (h0.1)
theorem valid16707 (v : Vars) : C16707 (valuation v) := by
  intro h0 h1
  exact h1 (h0.2.2.2.2.1)
theorem valid16732 (v : Vars) : C16732 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  exact Or.elim h0 (fun pos => h1 (pos)) (fun e1 => Or.elim e1 (fun pos => h2 (pos)) (fun e2 => Or.elim e2 (fun pos => h3 (pos)) (fun e3 => Or.elim e3 (fun pos => h4 (pos)) (fun e4 => Or.elim e4 (fun pos => h5 (pos)) (fun e5 => Or.elim e5 (fun pos => h6 (pos)) (fun e6 => Or.elim e6 (fun pos => h7 (pos)) (fun e7 => Or.elim e7 (fun pos => h8 (pos)) (fun e8 => Or.elim e8 (fun pos => h9 (pos)) (fun e9 => Or.elim e9 (fun pos => h10 (pos)) (fun e10 => Or.elim e10 (fun pos => h11 (pos)) (fun e11 => Or.elim e11 (fun pos => h12 (pos)) (fun e12 => Or.elim e12 (fun pos => h13 (pos)) (fun e13 => Or.elim e13 (fun pos => h14 (pos)) (fun e14 => Or.elim e14 (fun pos => h15 (pos)) (fun e15 => Or.elim e15 (fun pos => h16 (pos)) (fun e16 => Or.elim e16 (fun pos => h17 (pos)) (fun e17 => Or.elim e17 (fun pos => h18 (pos)) (fun e18 => Or.elim e18 (fun pos => h19 (pos)) (fun e19 => h20 (e19))))))))))))))))))))
theorem valid16906 (v : Vars) (inp : ∀ i, Input v i) : C16906 (valuation v) := by
  intro h0
  exact h0 (input41 v (inp 41))
theorem valid16926 (v : Vars) (inp : ∀ i, Input v i) : C16926 (valuation v) := by
  intro h0
  exact h0 (input61 v (inp 61))
theorem valid16927 (v : Vars) (inp : ∀ i, Input v i) : C16927 (valuation v) := by
  intro h0
  exact h0 (input62 v (inp 62))
theorem valid16943 (v : Vars) (inp : ∀ i, Input v i) : C16943 (valuation v) := by
  intro h0
  exact h0 (input78 v (inp 78))
theorem valid16963 (v : Vars) (inp : ∀ i, Input v i) : C16963 (valuation v) := by
  intro h0
  exact h0 (input98 v (inp 98))
theorem valid16979 (v : Vars) (inp : ∀ i, Input v i) : C16979 (valuation v) := by
  intro h0
  exact h0 (input114 v (inp 114))
theorem valid16980 (v : Vars) (inp : ∀ i, Input v i) : C16980 (valuation v) := by
  intro h0
  exact h0 (input115 v (inp 115))
theorem valid16994 (v : Vars) (inp : ∀ i, Input v i) : C16994 (valuation v) := by
  intro h0
  exact h0 (input129 v (inp 129))
theorem valid16996 (v : Vars) (inp : ∀ i, Input v i) : C16996 (valuation v) := by
  intro h0
  exact h0 (input131 v (inp 131))
theorem valid16997 (v : Vars) (inp : ∀ i, Input v i) : C16997 (valuation v) := by
  intro h0
  exact h0 (input132 v (inp 132))
theorem valid17041 (v : Vars) (inp : ∀ i, Input v i) : C17041 (valuation v) := by
  intro h0
  exact h0 (input176 v (inp 176))
theorem valid17042 (v : Vars) (inp : ∀ i, Input v i) : C17042 (valuation v) := by
  intro h0
  exact h0 (input177 v (inp 177))
theorem valid17043 (v : Vars) (inp : ∀ i, Input v i) : C17043 (valuation v) := by
  intro h0
  exact h0 (input178 v (inp 178))
theorem valid17092 (v : Vars) (inp : ∀ i, Input v i) : C17092 (valuation v) := by
  intro h0
  exact h0 (input227 v (inp 227))
theorem valid17108 (v : Vars) (inp : ∀ i, Input v i) : C17108 (valuation v) := by
  intro h0
  exact h0 (input243 v (inp 243))
theorem valid17240 (v : Vars) (inp : ∀ i, Input v i) : C17240 (valuation v) := by
  intro h0
  exact h0 (input375 v (inp 375))
theorem valid17269 (v : Vars) (inp : ∀ i, Input v i) : C17269 (valuation v) := by
  intro h0
  exact h0 (input404 v (inp 404))
theorem valid17273 (v : Vars) (inp : ∀ i, Input v i) : C17273 (valuation v) := by
  intro h0
  exact h0 (input408 v (inp 408))
theorem valid17289 (v : Vars) (inp : ∀ i, Input v i) : C17289 (valuation v) := by
  intro h0
  exact h0 (input424 v (inp 424))
theorem valid17294 (v : Vars) (inp : ∀ i, Input v i) : C17294 (valuation v) := by
  intro h0
  exact h0 (input429 v (inp 429))
theorem valid17328 (v : Vars) (inp : ∀ i, Input v i) : C17328 (valuation v) := by
  intro h0
  exact h0 (input463 v (inp 463))
theorem valid17329 (v : Vars) (inp : ∀ i, Input v i) : C17329 (valuation v) := by
  intro h0
  exact h0 (input464 v (inp 464))
theorem valid17369 (v : Vars) (inp : ∀ i, Input v i) : C17369 (valuation v) := by
  intro h0
  exact h0 (input504 v (inp 504))
theorem valid17375 (v : Vars) (inp : ∀ i, Input v i) : C17375 (valuation v) := by
  intro h0
  exact h0 (input510 v (inp 510))
theorem valid17384 (v : Vars) (inp : ∀ i, Input v i) : C17384 (valuation v) := by
  intro h0
  exact h0 (input519 v (inp 519))
theorem valid17387 (v : Vars) (inp : ∀ i, Input v i) : C17387 (valuation v) := by
  intro h0
  exact h0 (input522 v (inp 522))
theorem valid17501 (v : Vars) (inp : ∀ i, Input v i) : C17501 (valuation v) := by
  intro h0
  exact h0 (input636 v (inp 636))
theorem valid17506 (v : Vars) (inp : ∀ i, Input v i) : C17506 (valuation v) := by
  intro h0
  exact h0 (input641 v (inp 641))
theorem valid17702 (v : Vars) (inp : ∀ i, Input v i) : C17702 (valuation v) := by
  intro h0
  exact h0 (input837 v (inp 837))
theorem valid17765 (v : Vars) (inp : ∀ i, Input v i) : C17765 (valuation v) := by
  intro h0
  exact h0 (input900 v (inp 900))
theorem valid17767 (v : Vars) (inp : ∀ i, Input v i) : C17767 (valuation v) := by
  intro h0
  exact h0 (input902 v (inp 902))
theorem valid17809 (v : Vars) (inp : ∀ i, Input v i) : C17809 (valuation v) := by
  intro h0
  exact h0 (input944 v (inp 944))
theorem valid17825 (v : Vars) (inp : ∀ i, Input v i) : C17825 (valuation v) := by
  intro h0
  exact h0 (input960 v (inp 960))
theorem valid17830 (v : Vars) (inp : ∀ i, Input v i) : C17830 (valuation v) := by
  intro h0
  exact h0 (input965 v (inp 965))
theorem valid17831 (v : Vars) (inp : ∀ i, Input v i) : C17831 (valuation v) := by
  intro h0
  exact h0 (input966 v (inp 966))
theorem valid17832 (v : Vars) (inp : ∀ i, Input v i) : C17832 (valuation v) := by
  intro h0
  exact h0 (input967 v (inp 967))
theorem valid17838 (v : Vars) (inp : ∀ i, Input v i) : C17838 (valuation v) := by
  intro h0
  exact h0 (input973 v (inp 973))
theorem valid17840 (v : Vars) (inp : ∀ i, Input v i) : C17840 (valuation v) := by
  intro h0
  exact h0 (input975 v (inp 975))
theorem valid17905 (v : Vars) (inp : ∀ i, Input v i) : C17905 (valuation v) := by
  intro h0
  exact h0 (input1040 v (inp 1040))
theorem valid18155 (v : Vars) (inp : ∀ i, Input v i) : C18155 (valuation v) := by
  intro h0
  exact h0 (input1290 v (inp 1290))
theorem valid18497 (v : Vars) (inp : ∀ i, Input v i) : C18497 (valuation v) := by
  intro h0
  exact h0 (input1632 v (inp 1632))
theorem valid18498 (v : Vars) (inp : ∀ i, Input v i) : C18498 (valuation v) := by
  intro h0
  exact h0 (input1633 v (inp 1633))
theorem valid18717 (v : Vars) (inp : ∀ i, Input v i) : C18717 (valuation v) := by
  intro h0
  exact h0 (input1852 v (inp 1852))
theorem valid18718 (v : Vars) (inp : ∀ i, Input v i) : C18718 (valuation v) := by
  intro h0
  exact h0 (input1853 v (inp 1853))
theorem valid19030 (v : Vars) (inp : ∀ i, Input v i) : C19030 (valuation v) := by
  intro h0
  exact h0 (input2165 v (inp 2165))
theorem valid19031 (v : Vars) (inp : ∀ i, Input v i) : C19031 (valuation v) := by
  intro h0
  exact h0 (input2166 v (inp 2166))
theorem valid19036 (v : Vars) (inp : ∀ i, Input v i) : C19036 (valuation v) := by
  intro h0
  exact h0 (input2171 v (inp 2171))
theorem valid19045 (v : Vars) (inp : ∀ i, Input v i) : C19045 (valuation v) := by
  intro h0
  exact h0 (input2180 v (inp 2180))
theorem valid19048 (v : Vars) : C19048 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34343976960.conflict0 v h0 h1 h2
theorem valid19049 (v : Vars) : C19049 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34343976960.conflict1 v h0 h1 (le_of_not_gt h2)
theorem valid19050 (v : Vars) : C19050 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34343976960.conflict2 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid19051 (v : Vars) : C19051 (valuation v) := by
  intro h0 h1 h2
  exact E827Upper.Hard34343976960.conflict3 v h0 (le_of_not_gt h1) (le_of_not_gt h2)
theorem valid19052 (v : Vars) : C19052 (valuation v) := by
  intro h0 h1 h2 h3
  exact E827Upper.Hard34343976960.conflict4 v h0 h1 h2 (le_of_not_gt h3)
theorem valid19053 (v : Vars) : C19053 (valuation v) := by
  intro h0 h1 h2 h3
  exact E827Upper.Hard34343976960.conflict5 v h0 h1 h2 (le_of_not_gt h3)
theorem valid19054 (v : Vars) : C19054 (valuation v) := by
  intro h0 h1 h2 h3
  exact E827Upper.Hard34343976960.conflict6 v h0 h1 h2 (le_of_not_gt h3)
theorem valid19055 (v : Vars) : C19055 (valuation v) := by
  intro h0 h1 h2 h3
  exact E827Upper.Hard34343976960.conflict7 v h0 h1 (le_of_not_gt h2) (le_of_not_gt h3)
theorem valid19056 (v : Vars) : C19056 (valuation v) := by
  intro h0 h1 h2 h3
  exact E827Upper.Hard34343976960.conflict8 v h0 h1 h2 (le_of_not_gt h3)
theorem valid19057 (v : Vars) : C19057 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict9 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19058 (v : Vars) : C19058 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict10 v h0 h1 h2 h3 h4
theorem valid19059 (v : Vars) : C19059 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict11 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19060 (v : Vars) : C19060 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict12 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19061 (v : Vars) : C19061 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict13 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19062 (v : Vars) : C19062 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict14 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19063 (v : Vars) : C19063 (valuation v) := by
  intro h0 h1 h2 h3 h4
  exact E827Upper.Hard34343976960.conflict15 v h0 h1 h2 h3 (le_of_not_gt h4)
theorem valid19064 (v : Vars) : C19064 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact E827Upper.Hard34343976960.conflict16 v h0 h1 h2 h3 h4 h5
theorem valid19065 (v : Vars) : C19065 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact E827Upper.Hard34343976960.conflict17 v h0 h1 h2 h3 h4 (le_of_not_gt h5)
theorem valid19066 (v : Vars) : C19066 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact E827Upper.Hard34343976960.conflict18 v h0 h1 h2 h3 h4 (le_of_not_gt h5)
theorem valid19067 (v : Vars) : C19067 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact E827Upper.Hard34343976960.conflict19 v h0 h1 h2 h3 h4 (le_of_not_gt h5)
theorem valid19068 (v : Vars) : C19068 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5
  exact E827Upper.Hard34343976960.conflict20 v h0 h1 h2 h3 h4 (le_of_not_gt h5)
theorem valid19069 (v : Vars) : C19069 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict21 v h0 h1 h2 h3 h4 h5 h6
theorem valid19070 (v : Vars) : C19070 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict22 v h0 h1 h2 h3 h4 h5 h6
theorem valid19071 (v : Vars) : C19071 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict23 v h0 h1 h2 h3 h4 h5 h6
theorem valid19072 (v : Vars) : C19072 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict24 v h0 h1 h2 h3 h4 h5 h6
theorem valid19073 (v : Vars) : C19073 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict25 v h0 h1 h2 h3 h4 h5 (le_of_not_gt h6)
theorem valid19074 (v : Vars) : C19074 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict26 v h0 h1 h2 h3 h4 h5 (le_of_not_gt h6)
theorem valid19075 (v : Vars) : C19075 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict27 v h0 h1 h2 h3 h4 h5 (le_of_not_gt h6)
theorem valid19076 (v : Vars) : C19076 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6
  exact E827Upper.Hard34343976960.conflict28 v h0 h1 h2 h3 h4 h5 (le_of_not_gt h6)
theorem valid19077 (v : Vars) : C19077 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  exact E827Upper.Hard34343976960.conflict29 v h0 h1 h2 h3 h4 h5 h6 h7
theorem valid19078 (v : Vars) : C19078 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  exact E827Upper.Hard34343976960.conflict30 v h0 h1 h2 h3 h4 (le_of_not_gt h5) (le_of_not_gt h6) (le_of_not_gt h7)
theorem valid19079 (v : Vars) : C19079 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  exact E827Upper.Hard34343976960.conflict31 v h0 h1 h2 h3 h4 h5 h6 (le_of_not_gt h7)
theorem valid19080 (v : Vars) : C19080 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7
  exact E827Upper.Hard34343976960.conflict32 v h0 h1 h2 h3 h4 h5 h6 (le_of_not_gt h7)
theorem valid19081 (v : Vars) : C19081 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact E827Upper.Hard34343976960.conflict33 v h0 h1 h2 h3 h4 h5 h6 h7 h8
theorem valid19082 (v : Vars) : C19082 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact E827Upper.Hard34343976960.conflict34 v h0 h1 h2 h3 h4 h5 h6 h7 h8
theorem valid19083 (v : Vars) : C19083 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact E827Upper.Hard34343976960.conflict35 v h0 h1 h2 h3 h4 h5 h6 h7 (le_of_not_gt h8)
theorem valid19084 (v : Vars) : C19084 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact E827Upper.Hard34343976960.conflict36 v h0 h1 h2 h3 h4 h5 h6 h7 (le_of_not_gt h8)
theorem valid19085 (v : Vars) : C19085 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict37 v h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
theorem valid19086 (v : Vars) : C19086 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict38 v h0 h1 h2 h3 h4 h5 h6 h7 h8 (le_of_not_gt h9)
theorem valid19087 (v : Vars) : C19087 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict39 v h0 h1 h2 h3 h4 h5 h6 h7 h8 (le_of_not_gt h9)
theorem valid19088 (v : Vars) : C19088 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict40 v h0 h1 h2 h3 h4 h5 h6 h7 (le_of_not_gt h8) (le_of_not_gt h9)
theorem valid19089 (v : Vars) : C19089 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict41 v h0 h1 h2 h3 h4 h5 h6 h7 (le_of_not_gt h8) (le_of_not_gt h9)
theorem valid19090 (v : Vars) : C19090 (valuation v) := by
  intro h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact E827Upper.Hard34343976960.conflict42 v h0 h1 h2 h3 h4 h5 h6 h7 h8 (le_of_not_gt h9)
end E827Hard.M34343976960
