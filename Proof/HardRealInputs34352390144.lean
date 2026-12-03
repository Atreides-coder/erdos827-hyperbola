module

public import Proof.HardInput34352390144
public import Proof.E827UpperHardCoordinates

@[expose] public section

namespace E827Hard.M34352390144

set_option maxRecDepth 20000
private theorem four0123 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 3 < 0 :=
  signLow matched 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
private theorem four0124 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 4 < 0 :=
  signLow matched 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
private theorem four0125 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 5 < 0 :=
  signLow matched 0 1 2 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0126 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 6 < 0 :=
  signLow matched 0 1 2 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0134 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 4 < 0 :=
  signLow matched 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
private theorem four0135 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 5 < 0 :=
  signLow matched 0 1 3 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0136 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 6 < 0 :=
  signLow matched 0 1 3 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0145 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 4 + L (realVars x) 5 < 0 :=
  signLow matched 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0146 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 4 + L (realVars x) 6 < 0 :=
  signLow matched 0 1 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0156 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 1 + L (realVars x) 5 + L (realVars x) 6 < 0 :=
  signLow matched 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0234 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 4 < 0 :=
  signLow matched 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
private theorem four0235 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 5 < 0 :=
  signLow matched 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0236 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 6 < 0 :=
  signLow matched 0 2 3 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0245 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 4 + L (realVars x) 5 :=
  signHigh matched 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0246 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 4 + L (realVars x) 6 :=
  signHigh matched 0 2 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0256 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 2 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0345 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 5 :=
  signHigh matched 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four0346 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 6 :=
  signHigh matched 0 3 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0356 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 3 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four0456 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 0 + L (realVars x) 4 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 0 4 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1234 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 4 < 0 :=
  signLow matched 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
private theorem four1235 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 5 < 0 :=
  signLow matched 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
private theorem four1236 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 6 < 0 :=
  signLow matched 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1245 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 4 + L (realVars x) 5 :=
  signHigh matched 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four1246 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 4 + L (realVars x) 6 :=
  signHigh matched 1 2 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1256 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 2 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1345 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 5 :=
  signHigh matched 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four1346 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 6 :=
  signHigh matched 1 3 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1356 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 3 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four1456 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 1 + L (realVars x) 4 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 1 4 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four2345 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 5 :=
  signHigh matched 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
private theorem four2346 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 6 :=
  signHigh matched 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
private theorem four2356 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 2 + L (realVars x) 3 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four2456 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 2 + L (realVars x) 4 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
private theorem four3456 {x : Fin 7 → ℝ} (matched : Matches x 34352390144) :
    0 < L (realVars x) 3 + L (realVars x) 4 + L (realVars x) 5 + L (realVars x) 6 :=
  signHigh matched 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
def Windows (v : Vars) : Prop := ∀ k : Fin 21, Input v (2162+k.val)
private theorem validBlock0 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block0 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 0 1 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 1 => by
    apply geoSwap_negative x hp ord 0 2 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 2 => by
    apply geoSwap_negative x hp ord 0 3 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 3 => by
    apply geoSwap_negative x hp ord 0 4 0 0 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 4 => by
    apply geoSwap_negative x hp ord 0 5 0 0 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 0 6 0 0 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 1 2 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 7 => by
    apply geoSwap_negative x hp ord 1 3 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 8 => by
    apply geoSwap_negative x hp ord 1 4 0 0 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 9 => by
    apply geoSwap_negative x hp ord 1 5 0 0 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 10 => by
    apply geoSwap_negative x hp ord 1 6 0 0 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 11 => by
    apply geoSwap_negative x hp ord 2 3 0 0 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 2 4 0 0 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 2 5 0 0 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 2 6 0 0 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 15 => by
    apply geoSwap_negative x hp ord 3 4 0 0 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 16 => by
    apply geoSwap_negative x hp ord 3 5 0 0 (by decide)
    linarith only [four0135 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 17 => by
    apply geoSwap_negative x hp ord 3 6 0 0 (by decide)
    linarith only [four0136 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 18 => by
    apply geoSwap_negative x hp ord 4 5 0 0 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 19 => by
    apply geoSwap_negative x hp ord 4 6 0 0 (by decide)
    linarith only [four0146 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 20 => by
    apply geoSwap_negative x hp ord 5 6 0 0 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 21 => by
    apply geoSwap_negative x hp ord 0 1 0 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 0 2 0 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 23 => by
    apply geoSwap_negative x hp ord 0 3 0 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 24 => by
    apply geoSwap_negative x hp ord 0 4 0 1 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 0 5 0 1 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 6 0 1 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 27 => by
    apply geoSwap_negative x hp ord 1 2 0 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 1 3 0 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 1 4 0 1 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 1 5 0 1 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 1 6 0 1 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | _ + 32 => trivial
private theorem validBlock1 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block1 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 2 3 0 1 (by decide)
    linarith only [four0123 matched]
  | 1 => by
    apply geoSwap_negative x hp ord 2 4 0 1 (by decide)
    linarith only [four0124 matched]
  | 2 => by
    apply geoSwap_negative x hp ord 2 5 0 1 (by decide)
    linarith only [four0125 matched]
  | 3 => by
    apply geoSwap_negative x hp ord 2 6 0 1 (by decide)
    linarith only [four0126 matched]
  | 4 => by
    apply geoSwap_negative x hp ord 3 4 0 1 (by decide)
    linarith only [four0134 matched]
  | 5 => by
    apply geoSwap_negative x hp ord 3 5 0 1 (by decide)
    linarith only [four0135 matched]
  | 6 => by
    apply geoSwap_negative x hp ord 3 6 0 1 (by decide)
    linarith only [four0136 matched]
  | 7 => by
    apply geoSwap_negative x hp ord 4 5 0 1 (by decide)
    linarith only [four0145 matched]
  | 8 => by
    apply geoSwap_negative x hp ord 4 6 0 1 (by decide)
    linarith only [four0146 matched]
  | 9 => by
    apply geoSwap_negative x hp ord 5 6 0 1 (by decide)
    linarith only [four0156 matched]
  | 10 => by
    apply geoSwap_negative x hp ord 0 1 0 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 11 => by
    apply geoSwap_negative x hp ord 0 2 0 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 0 3 0 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 0 4 0 2 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 0 5 0 2 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 15 => by
    apply geoSwap_negative x hp ord 0 6 0 2 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 16 => by
    apply geoSwap_negative x hp ord 1 2 0 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 17 => by
    apply geoSwap_negative x hp ord 1 3 0 2 (by decide)
    linarith only [four0123 matched]
  | 18 => by
    apply geoSwap_negative x hp ord 1 4 0 2 (by decide)
    linarith only [four0124 matched]
  | 19 => by
    apply geoSwap_negative x hp ord 1 5 0 2 (by decide)
    linarith only [four0125 matched]
  | 20 => by
    apply geoSwap_negative x hp ord 1 6 0 2 (by decide)
    linarith only [four0126 matched]
  | 21 => by
    apply geoSwap_negative x hp ord 2 3 0 2 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 2 4 0 2 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 23 => by
    apply geoSwap_negative x hp ord 2 5 0 2 (by decide)
    linarith only [four0235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 24 => by
    apply geoSwap_negative x hp ord 2 6 0 2 (by decide)
    linarith only [four0236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 3 4 0 2 (by decide)
    linarith only [four0234 matched]
  | 26 => by
    apply geoSwap_negative x hp ord 3 5 0 2 (by decide)
    linarith only [four0235 matched]
  | 27 => by
    apply geoSwap_negative x hp ord 3 6 0 2 (by decide)
    linarith only [four0236 matched]
  | 28 => by
    apply (geoSwap x hp ord 4 5 0 2 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 29 => by
    apply (geoSwap x hp ord 4 6 0 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 5 6 0 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 0 1 0 3 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | _ + 32 => trivial
private theorem validBlock2 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block2 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 0 2 0 3 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 1 => by
    apply geoSwap_negative x hp ord 0 3 0 3 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 2 => by
    apply geoSwap_negative x hp ord 0 4 0 3 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 3 => by
    apply geoSwap_negative x hp ord 0 5 0 3 (by decide)
    linarith only [four0135 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 4 => by
    apply geoSwap_negative x hp ord 0 6 0 3 (by decide)
    linarith only [four0136 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 1 2 0 3 (by decide)
    linarith only [four0123 matched]
  | 6 => by
    apply geoSwap_negative x hp ord 1 3 0 3 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 7 => by
    apply geoSwap_negative x hp ord 1 4 0 3 (by decide)
    linarith only [four0134 matched]
  | 8 => by
    apply geoSwap_negative x hp ord 1 5 0 3 (by decide)
    linarith only [four0135 matched]
  | 9 => by
    apply geoSwap_negative x hp ord 1 6 0 3 (by decide)
    linarith only [four0136 matched]
  | 10 => by
    apply geoSwap_negative x hp ord 2 3 0 3 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 11 => by
    apply geoSwap_negative x hp ord 2 4 0 3 (by decide)
    linarith only [four0234 matched]
  | 12 => by
    apply geoSwap_negative x hp ord 2 5 0 3 (by decide)
    linarith only [four0235 matched]
  | 13 => by
    apply geoSwap_negative x hp ord 2 6 0 3 (by decide)
    linarith only [four0236 matched]
  | 14 => by
    apply (geoSwap x hp ord 4 5 0 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 4 6 0 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 5 6 0 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply geoSwap_negative x hp ord 0 1 0 4 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 18 => by
    apply geoSwap_negative x hp ord 0 2 0 4 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 19 => by
    apply geoSwap_negative x hp ord 0 3 0 4 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 20 => by
    apply geoSwap_negative x hp ord 0 4 0 4 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 21 => by
    apply geoSwap_negative x hp ord 0 5 0 4 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 0 6 0 4 (by decide)
    linarith only [four0146 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 23 => by
    apply geoSwap_negative x hp ord 1 2 0 4 (by decide)
    linarith only [four0124 matched]
  | 24 => by
    apply geoSwap_negative x hp ord 1 3 0 4 (by decide)
    linarith only [four0134 matched]
  | 25 => by
    apply geoSwap_negative x hp ord 1 4 0 4 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 1 5 0 4 (by decide)
    linarith only [four0145 matched]
  | 27 => by
    apply geoSwap_negative x hp ord 1 6 0 4 (by decide)
    linarith only [four0146 matched]
  | 28 => by
    apply geoSwap_negative x hp ord 2 3 0 4 (by decide)
    linarith only [four0234 matched]
  | 29 => by
    apply (geoSwap x hp ord 2 5 0 4 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 30 => by
    apply (geoSwap x hp ord 2 6 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 3 5 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | _ + 32 => trivial
private theorem validBlock3 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block3 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 3 6 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 4 5 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 4 6 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 5 6 0 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply geoSwap_negative x hp ord 0 1 0 5 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 0 2 0 5 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 0 3 0 5 (by decide)
    linarith only [four0135 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 7 => by
    apply geoSwap_negative x hp ord 0 4 0 5 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 8 => by
    apply geoSwap_negative x hp ord 0 5 0 5 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply geoSwap_negative x hp ord 0 6 0 5 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 10 => by
    apply geoSwap_negative x hp ord 1 2 0 5 (by decide)
    linarith only [four0125 matched]
  | 11 => by
    apply geoSwap_negative x hp ord 1 3 0 5 (by decide)
    linarith only [four0135 matched]
  | 12 => by
    apply geoSwap_negative x hp ord 1 4 0 5 (by decide)
    linarith only [four0145 matched]
  | 13 => by
    apply geoSwap_negative x hp ord 1 5 0 5 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 1 6 0 5 (by decide)
    linarith only [four0156 matched]
  | 15 => by
    apply geoSwap_negative x hp ord 2 3 0 5 (by decide)
    linarith only [four0235 matched]
  | 16 => by
    apply (geoSwap x hp ord 2 4 0 5 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 17 => by
    apply (geoSwap x hp ord 2 5 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 2 6 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 3 4 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 3 5 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 3 6 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 4 5 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 4 6 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    apply (geoSwap x hp ord 5 6 0 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 0 1 0 6 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 2 0 6 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 27 => by
    apply geoSwap_negative x hp ord 0 3 0 6 (by decide)
    linarith only [four0136 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 0 4 0 6 (by decide)
    linarith only [four0146 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 0 5 0 6 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 1 2 0 6 (by decide)
    linarith only [four0126 matched]
  | 31 => by
    apply geoSwap_negative x hp ord 1 3 0 6 (by decide)
    linarith only [four0136 matched]
  | _ + 32 => trivial
private theorem validBlock4 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block4 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 1 4 0 6 (by decide)
    linarith only [four0146 matched]
  | 1 => by
    apply geoSwap_negative x hp ord 1 5 0 6 (by decide)
    linarith only [four0156 matched]
  | 2 => by
    apply geoSwap_negative x hp ord 2 3 0 6 (by decide)
    linarith only [four0236 matched]
  | 3 => by
    apply (geoSwap x hp ord 2 4 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 2 5 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 2 6 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 3 4 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 3 5 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 3 6 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 4 5 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 4 6 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 5 6 0 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 0 1 1 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 0 2 1 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 0 3 1 1 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 15 => by
    apply geoSwap_negative x hp ord 0 4 1 1 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 16 => by
    apply geoSwap_negative x hp ord 0 5 1 1 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 17 => by
    apply geoSwap_negative x hp ord 0 6 1 1 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 18 => by
    apply geoSwap_negative x hp ord 1 2 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 19 => by
    apply geoSwap_negative x hp ord 1 3 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 20 => by
    apply geoSwap_negative x hp ord 1 4 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 21 => by
    apply geoSwap_negative x hp ord 1 5 1 1 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 1 6 1 1 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (1 : Fin 7) < 3 by decide)]
  | 23 => by
    apply geoSwap_negative x hp ord 2 3 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 24 => by
    apply geoSwap_negative x hp ord 2 4 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 2 5 1 1 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 2 6 1 1 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 27 => by
    apply geoSwap_negative x hp ord 3 4 1 1 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 3 5 1 1 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 3 6 1 1 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 0 1 1 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 0 2 1 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | _ + 32 => trivial
private theorem validBlock5 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block5 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 0 3 1 2 (by decide)
    linarith only [four0123 matched]
  | 1 => by
    apply geoSwap_negative x hp ord 0 4 1 2 (by decide)
    linarith only [four0124 matched]
  | 2 => by
    apply geoSwap_negative x hp ord 0 5 1 2 (by decide)
    linarith only [four0125 matched]
  | 3 => by
    apply geoSwap_negative x hp ord 0 6 1 2 (by decide)
    linarith only [four0126 matched]
  | 4 => by
    apply geoSwap_negative x hp ord 1 2 1 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 1 3 1 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 1 4 1 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 7 => by
    apply geoSwap_negative x hp ord 1 5 1 2 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 8 => by
    apply geoSwap_negative x hp ord 1 6 1 2 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 9 => by
    apply geoSwap_negative x hp ord 2 3 1 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 10 => by
    apply geoSwap_negative x hp ord 2 4 1 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 11 => by
    apply geoSwap_negative x hp ord 2 5 1 2 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 2 6 1 2 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 3 4 1 2 (by decide)
    linarith only [four1234 matched]
  | 14 => by
    apply geoSwap_negative x hp ord 3 5 1 2 (by decide)
    linarith only [four1235 matched]
  | 15 => by
    apply geoSwap_negative x hp ord 3 6 1 2 (by decide)
    linarith only [four1236 matched]
  | 16 => by
    apply (geoSwap x hp ord 4 5 1 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 4 6 1 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 5 6 1 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply geoSwap_negative x hp ord 0 1 1 3 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 20 => by
    apply geoSwap_negative x hp ord 0 2 1 3 (by decide)
    linarith only [four0123 matched]
  | 21 => by
    apply geoSwap_negative x hp ord 0 3 1 3 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 0 4 1 3 (by decide)
    linarith only [four0134 matched]
  | 23 => by
    apply geoSwap_negative x hp ord 0 5 1 3 (by decide)
    linarith only [four0135 matched]
  | 24 => by
    apply geoSwap_negative x hp ord 0 6 1 3 (by decide)
    linarith only [four0136 matched]
  | 25 => by
    apply geoSwap_negative x hp ord 1 2 1 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 1 3 1 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 27 => by
    apply geoSwap_negative x hp ord 1 4 1 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 1 5 1 3 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 1 6 1 3 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 2 3 1 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 2 4 1 3 (by decide)
    linarith only [four1234 matched]
  | _ + 32 => trivial
private theorem validBlock6 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block6 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 2 5 1 3 (by decide)
    linarith only [four1235 matched]
  | 1 => by
    apply geoSwap_negative x hp ord 2 6 1 3 (by decide)
    linarith only [four1236 matched]
  | 2 => by
    apply (geoSwap x hp ord 4 5 1 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 4 6 1 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 5 6 1 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 0 1 1 4 (by decide)
    linarith only [four0124 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 0 2 1 4 (by decide)
    linarith only [four0124 matched]
  | 7 => by
    apply geoSwap_negative x hp ord 0 3 1 4 (by decide)
    linarith only [four0134 matched]
  | 8 => by
    apply geoSwap_negative x hp ord 0 4 1 4 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 9 => by
    apply geoSwap_negative x hp ord 0 5 1 4 (by decide)
    linarith only [four0145 matched]
  | 10 => by
    apply geoSwap_negative x hp ord 0 6 1 4 (by decide)
    linarith only [four0146 matched]
  | 11 => by
    apply geoSwap_negative x hp ord 1 2 1 4 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 1 3 1 4 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 2 3 1 4 (by decide)
    linarith only [four1234 matched]
  | 14 => by
    apply (geoSwap x hp ord 2 5 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 2 6 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 3 5 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 3 6 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 4 5 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 4 6 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 5 6 1 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply geoSwap_negative x hp ord 0 1 1 5 (by decide)
    linarith only [four0125 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 0 2 1 5 (by decide)
    linarith only [four0125 matched]
  | 23 => by
    apply geoSwap_negative x hp ord 0 3 1 5 (by decide)
    linarith only [four0135 matched]
  | 24 => by
    apply geoSwap_negative x hp ord 0 4 1 5 (by decide)
    linarith only [four0145 matched]
  | 25 => by
    apply geoSwap_negative x hp ord 0 5 1 5 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 6 1 5 (by decide)
    linarith only [four0156 matched]
  | 27 => by
    apply geoSwap_negative x hp ord 1 2 1 5 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 1 3 1 5 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 2 3 1 5 (by decide)
    linarith only [four1235 matched]
  | 30 => by
    apply (geoSwap x hp ord 2 4 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 2 5 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | _ + 32 => trivial
private theorem validBlock7 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block7 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 2 6 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 3 4 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 3 5 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 3 6 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 4 5 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 4 6 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 5 6 1 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply geoSwap_negative x hp ord 0 1 1 6 (by decide)
    linarith only [four0126 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 8 => by
    apply geoSwap_negative x hp ord 0 2 1 6 (by decide)
    linarith only [four0126 matched]
  | 9 => by
    apply geoSwap_negative x hp ord 0 3 1 6 (by decide)
    linarith only [four0136 matched]
  | 10 => by
    apply geoSwap_negative x hp ord 0 4 1 6 (by decide)
    linarith only [four0146 matched]
  | 11 => by
    apply geoSwap_negative x hp ord 0 5 1 6 (by decide)
    linarith only [four0156 matched]
  | 12 => by
    apply geoSwap_negative x hp ord 1 2 1 6 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 1 3 1 6 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (1 : Fin 7) < 2 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 2 3 1 6 (by decide)
    linarith only [four1236 matched]
  | 15 => by
    apply (geoSwap x hp ord 2 4 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 2 5 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 2 6 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 3 4 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 3 5 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 3 6 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 4 5 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 4 6 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 5 6 1 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    apply geoSwap_negative x hp ord 0 1 2 2 (by decide)
    linarith only [four0123 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 0 2 2 2 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 3 2 2 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 27 => by
    apply geoSwap_negative x hp ord 0 4 2 2 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 28 => by
    apply geoSwap_negative x hp ord 0 5 2 2 (by decide)
    linarith only [four0235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 29 => by
    apply geoSwap_negative x hp ord 0 6 2 2 (by decide)
    linarith only [four0236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 1 2 2 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 1 3 2 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | _ + 32 => trivial
private theorem validBlock8 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block8 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 1 4 2 2 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 1 => by
    apply geoSwap_negative x hp ord 1 5 2 2 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 2 => by
    apply geoSwap_negative x hp ord 1 6 2 2 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 4 5 2 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 4 6 2 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 5 6 2 2 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 0 1 2 3 (by decide)
    linarith only [four0123 matched]
  | 7 => by
    apply geoSwap_negative x hp ord 0 2 2 3 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 8 => by
    apply geoSwap_negative x hp ord 0 3 2 3 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 9 => by
    apply geoSwap_negative x hp ord 0 4 2 3 (by decide)
    linarith only [four0234 matched]
  | 10 => by
    apply geoSwap_negative x hp ord 0 5 2 3 (by decide)
    linarith only [four0235 matched]
  | 11 => by
    apply geoSwap_negative x hp ord 0 6 2 3 (by decide)
    linarith only [four0236 matched]
  | 12 => by
    apply geoSwap_negative x hp ord 1 2 2 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 1 3 2 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 1 4 2 3 (by decide)
    linarith only [four1234 matched]
  | 15 => by
    apply geoSwap_negative x hp ord 1 5 2 3 (by decide)
    linarith only [four1235 matched]
  | 16 => by
    apply geoSwap_negative x hp ord 1 6 2 3 (by decide)
    linarith only [four1236 matched]
  | 17 => by
    apply (geoSwap x hp ord 4 5 2 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 4 6 2 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 5 6 2 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply geoSwap_negative x hp ord 0 1 2 4 (by decide)
    linarith only [four0124 matched]
  | 21 => by
    apply geoSwap_negative x hp ord 0 2 2 4 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 0 3 2 4 (by decide)
    linarith only [four0234 matched]
  | 23 => by
    apply (geoSwap x hp ord 0 5 2 4 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 24 => by
    apply (geoSwap x hp ord 0 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply geoSwap_negative x hp ord 1 2 2 4 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 1 3 2 4 (by decide)
    linarith only [four1234 matched]
  | 27 => by
    apply (geoSwap x hp ord 1 5 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 1 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 2 5 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 2 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 3 5 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | _ + 32 => trivial
private theorem validBlock9 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block9 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 3 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 4 5 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 4 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 5 6 2 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply geoSwap_negative x hp ord 0 1 2 5 (by decide)
    linarith only [four0125 matched]
  | 5 => by
    apply geoSwap_negative x hp ord 0 2 2 5 (by decide)
    linarith only [four0235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 6 => by
    apply geoSwap_negative x hp ord 0 3 2 5 (by decide)
    linarith only [four0235 matched]
  | 7 => by
    apply (geoSwap x hp ord 0 4 2 5 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 8 => by
    apply (geoSwap x hp ord 0 5 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 0 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 10 => by
    apply geoSwap_negative x hp ord 1 2 2 5 (by decide)
    linarith only [four1235 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 11 => by
    apply geoSwap_negative x hp ord 1 3 2 5 (by decide)
    linarith only [four1235 matched]
  | 12 => by
    apply (geoSwap x hp ord 1 4 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 1 5 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 1 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 2 4 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 2 5 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 2 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 3 4 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 3 5 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 3 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 4 5 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 4 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 5 6 2 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    apply geoSwap_negative x hp ord 0 1 2 6 (by decide)
    linarith only [four0126 matched]
  | 25 => by
    apply geoSwap_negative x hp ord 0 2 2 6 (by decide)
    linarith only [four0236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 3 2 6 (by decide)
    linarith only [four0236 matched]
  | 27 => by
    apply (geoSwap x hp ord 0 4 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 0 5 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 0 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 30 => by
    apply geoSwap_negative x hp ord 1 2 2 6 (by decide)
    linarith only [four1236 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 31 => by
    apply geoSwap_negative x hp ord 1 3 2 6 (by decide)
    linarith only [four1236 matched]
  | _ + 32 => trivial
private theorem validBlock10 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block10 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 1 4 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 1 5 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 1 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 2 4 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 2 5 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 2 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 3 4 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 3 5 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 3 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 4 5 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 4 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 5 6 2 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply geoSwap_negative x hp ord 0 1 3 3 (by decide)
    linarith only [four0134 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 13 => by
    apply geoSwap_negative x hp ord 0 2 3 3 (by decide)
    linarith only [four0234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 14 => by
    apply geoSwap_negative x hp ord 1 2 3 3 (by decide)
    linarith only [four1234 matched, geoInc x hp ord (show (3 : Fin 7) < 4 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 4 5 3 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 4 6 3 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 5 6 3 3 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply geoSwap_negative x hp ord 0 1 3 4 (by decide)
    linarith only [four0134 matched]
  | 19 => by
    apply geoSwap_negative x hp ord 0 2 3 4 (by decide)
    linarith only [four0234 matched]
  | 20 => by
    apply (geoSwap x hp ord 0 5 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 0 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply geoSwap_negative x hp ord 1 2 3 4 (by decide)
    linarith only [four1234 matched]
  | 23 => by
    apply (geoSwap x hp ord 1 5 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 24 => by
    apply (geoSwap x hp ord 1 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply (geoSwap x hp ord 2 5 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 26 => by
    apply (geoSwap x hp ord 2 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 27 => by
    apply (geoSwap x hp ord 3 5 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 3 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 4 5 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 4 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 5 6 3 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | _ + 32 => trivial
private theorem validBlock11 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block11 (realVars x) j
  | 0 => by
    apply geoSwap_negative x hp ord 0 1 3 5 (by decide)
    linarith only [four0135 matched]
  | 1 => by
    apply geoSwap_negative x hp ord 0 2 3 5 (by decide)
    linarith only [four0235 matched]
  | 2 => by
    apply (geoSwap x hp ord 0 4 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 0 5 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 0 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 1 2 3 5 (by decide)
    linarith only [four1235 matched]
  | 6 => by
    apply (geoSwap x hp ord 1 4 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 1 5 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 1 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 2 4 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 2 5 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 2 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply (geoSwap x hp ord 3 4 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 3 5 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 3 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 4 5 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 4 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 5 6 3 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply geoSwap_negative x hp ord 0 1 3 6 (by decide)
    linarith only [four0136 matched]
  | 19 => by
    apply geoSwap_negative x hp ord 0 2 3 6 (by decide)
    linarith only [four0236 matched]
  | 20 => by
    apply (geoSwap x hp ord 0 4 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 0 5 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 0 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply geoSwap_negative x hp ord 1 2 3 6 (by decide)
    linarith only [four1236 matched]
  | 24 => by
    apply (geoSwap x hp ord 1 4 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply (geoSwap x hp ord 1 5 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 26 => by
    apply (geoSwap x hp ord 1 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 27 => by
    apply (geoSwap x hp ord 2 4 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 2 5 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 2 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 3 4 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 3 5 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | _ + 32 => trivial
private theorem validBlock12 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block12 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 3 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 4 5 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 4 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 5 6 3 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply geoSwap_negative x hp ord 0 1 4 4 (by decide)
    linarith only [four0145 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 0 5 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 0 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 1 5 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 1 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 2 5 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 2 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 3 5 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 12 => by
    apply (geoSwap x hp ord 3 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 4 5 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 4 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 5 6 4 4 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply geoSwap_negative x hp ord 0 1 4 5 (by decide)
    linarith only [four0145 matched]
  | 17 => by
    apply (geoSwap x hp ord 0 2 4 5 (by decide)).1.mpr
    linarith only [four0245 matched]
  | 18 => by
    apply (geoSwap x hp ord 0 3 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 0 4 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 0 5 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 0 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 1 2 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 1 3 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 24 => by
    apply (geoSwap x hp ord 1 4 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 25 => by
    apply (geoSwap x hp ord 1 5 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 26 => by
    apply (geoSwap x hp ord 1 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 27 => by
    apply (geoSwap x hp ord 2 3 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 2 4 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 2 5 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 2 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 3 4 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide)]
  | _ + 32 => trivial
private theorem validBlock13 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block13 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 3 5 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 3 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 4 5 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 4 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 5 6 4 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply geoSwap_negative x hp ord 0 1 4 6 (by decide)
    linarith only [four0146 matched]
  | 6 => by
    apply (geoSwap x hp ord 0 2 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 0 3 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 0 4 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 0 5 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 0 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 1 2 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply (geoSwap x hp ord 1 3 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 1 4 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 1 5 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 1 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 2 3 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 2 4 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 2 5 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 2 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 3 4 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 3 5 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 3 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 4 5 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    apply (geoSwap x hp ord 4 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply (geoSwap x hp ord 5 6 4 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 26 => by
    apply geoSwap_negative x hp ord 0 1 5 5 (by decide)
    linarith only [four0156 matched, geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 27 => by
    apply (geoSwap x hp ord 0 2 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 0 3 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 0 4 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 0 5 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 0 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | _ + 32 => trivial
private theorem validBlock14 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block14 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 1 2 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 1 3 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 1 4 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 1 5 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 1 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 2 3 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 2 4 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 2 5 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 2 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 3 4 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 3 5 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 3 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply (geoSwap x hp ord 4 5 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 4 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 5 6 5 5 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 5 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply geoSwap_negative x hp ord 0 1 5 6 (by decide)
    linarith only [four0156 matched]
  | 16 => by
    apply (geoSwap x hp ord 0 2 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 0 3 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 0 4 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 0 5 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 0 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 1 2 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 1 3 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 1 4 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    apply (geoSwap x hp ord 1 5 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 25 => by
    apply (geoSwap x hp ord 1 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 26 => by
    apply (geoSwap x hp ord 2 3 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 27 => by
    apply (geoSwap x hp ord 2 4 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 28 => by
    apply (geoSwap x hp ord 2 5 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 29 => by
    apply (geoSwap x hp ord 2 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 30 => by
    apply (geoSwap x hp ord 3 4 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 31 => by
    apply (geoSwap x hp ord 3 5 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | _ + 32 => trivial
private theorem validBlock15 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block15 (realVars x) j
  | 0 => by
    apply (geoSwap x hp ord 3 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 1 => by
    apply (geoSwap x hp ord 4 5 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 5 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 2 => by
    apply (geoSwap x hp ord 4 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 3 => by
    apply (geoSwap x hp ord 5 6 5 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 5 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 4 => by
    apply (geoSwap x hp ord 0 2 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 5 => by
    apply (geoSwap x hp ord 0 3 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 6 => by
    apply (geoSwap x hp ord 0 4 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 7 => by
    apply (geoSwap x hp ord 0 5 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 8 => by
    apply (geoSwap x hp ord 0 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 9 => by
    apply (geoSwap x hp ord 1 2 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 10 => by
    apply (geoSwap x hp ord 1 3 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 11 => by
    apply (geoSwap x hp ord 1 4 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 12 => by
    apply (geoSwap x hp ord 1 5 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 13 => by
    apply (geoSwap x hp ord 1 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 1 by decide), geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 14 => by
    apply (geoSwap x hp ord 2 3 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 3 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 15 => by
    apply (geoSwap x hp ord 2 4 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 16 => by
    apply (geoSwap x hp ord 2 5 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 17 => by
    apply (geoSwap x hp ord 2 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 2 by decide), geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 18 => by
    apply (geoSwap x hp ord 3 4 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 4 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 19 => by
    apply (geoSwap x hp ord 3 5 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 20 => by
    apply (geoSwap x hp ord 3 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 3 by decide), geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 21 => by
    apply (geoSwap x hp ord 4 5 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 5 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 22 => by
    apply (geoSwap x hp ord 4 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 4 by decide), geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 23 => by
    apply (geoSwap x hp ord 5 6 6 6 (by decide)).1.mpr
    linarith only [four0245 matched, geoInc x hp ord (show (0 : Fin 7) < 5 by decide), geoInc x hp ord (show (2 : Fin 7) < 6 by decide), geoInc x hp ord (show (4 : Fin 7) < 6 by decide), geoInc x hp ord (show (5 : Fin 7) < 6 by decide)]
  | 24 => by
    exact geoMonge x hp ord 0 1 0 1 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 0 1 0 2 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 0 1 0 3 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 0 1 0 4 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 0 1 0 5 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 0 1 0 6 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 0 1 1 2 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 0 1 1 3 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock16 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block16 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 0 1 1 4 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 0 1 1 5 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 0 1 1 6 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 0 1 2 3 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 0 1 2 4 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 0 1 2 5 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 0 1 2 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 0 1 3 4 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 0 1 3 5 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 0 1 3 6 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 0 1 4 5 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 0 1 4 6 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 0 1 5 6 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 0 2 0 1 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 0 2 0 2 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 0 2 0 3 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 0 2 0 4 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 0 2 0 5 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 0 2 0 6 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 0 2 1 2 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 0 2 1 3 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 0 2 1 4 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 0 2 1 5 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 0 2 1 6 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 0 2 2 3 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 0 2 2 4 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 0 2 2 5 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 0 2 2 6 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 0 2 3 4 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 0 2 3 5 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 0 2 3 6 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 0 2 4 5 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock17 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block17 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 0 2 4 6 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 0 2 5 6 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 0 3 0 1 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 0 3 0 2 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 0 3 0 3 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 0 3 0 4 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 0 3 0 5 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 0 3 0 6 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 0 3 1 2 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 0 3 1 3 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 0 3 1 4 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 0 3 1 5 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 0 3 1 6 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 0 3 2 3 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 0 3 2 4 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 0 3 2 5 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 0 3 2 6 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 0 3 3 4 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 0 3 3 5 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 0 3 3 6 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 0 3 4 5 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 0 3 4 6 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 0 3 5 6 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 0 4 0 1 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 0 4 0 2 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 0 4 0 3 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 0 4 0 4 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 0 4 0 5 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 0 4 0 6 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 0 4 1 2 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 0 4 1 3 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 0 4 1 4 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock18 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block18 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 0 4 1 5 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 0 4 1 6 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 0 4 2 3 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 0 4 2 4 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 0 4 2 5 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 0 4 2 6 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 0 4 3 4 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 0 4 3 5 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 0 4 3 6 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 0 4 4 5 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 0 4 4 6 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 0 4 5 6 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 0 5 0 1 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 0 5 0 2 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 0 5 0 3 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 0 5 0 4 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 0 5 0 5 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 0 5 0 6 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 0 5 1 2 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 0 5 1 3 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 0 5 1 4 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 0 5 1 5 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 0 5 1 6 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 0 5 2 3 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 0 5 2 4 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 0 5 2 5 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 0 5 2 6 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 0 5 3 4 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 0 5 3 5 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 0 5 3 6 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 0 5 4 5 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 0 5 4 6 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock19 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block19 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 0 5 5 6 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 0 6 0 1 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 0 6 0 2 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 0 6 0 3 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 0 6 0 4 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 0 6 0 5 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 0 6 0 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 0 6 1 2 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 0 6 1 3 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 0 6 1 4 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 0 6 1 5 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 0 6 1 6 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 0 6 2 3 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 0 6 2 4 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 0 6 2 5 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 0 6 2 6 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 0 6 3 4 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 0 6 3 5 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 0 6 3 6 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 0 6 4 5 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 0 6 4 6 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 0 6 5 6 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 1 2 0 1 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 1 2 0 2 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 1 2 0 3 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 1 2 0 4 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 1 2 0 5 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 1 2 0 6 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 1 2 1 2 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 1 2 1 3 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 1 2 1 4 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 1 2 1 5 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock20 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block20 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 1 2 1 6 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 1 2 2 3 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 1 2 2 4 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 1 2 2 5 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 1 2 2 6 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 1 2 3 4 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 1 2 3 5 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 1 2 3 6 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 1 2 4 5 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 1 2 4 6 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 1 2 5 6 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 1 3 0 1 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 1 3 0 2 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 1 3 0 3 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 1 3 0 4 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 1 3 0 5 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 1 3 0 6 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 1 3 1 2 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 1 3 1 3 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 1 3 1 4 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 1 3 1 5 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 1 3 1 6 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 1 3 2 3 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 1 3 2 4 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 1 3 2 5 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 1 3 2 6 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 1 3 3 4 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 1 3 3 5 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 1 3 3 6 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 1 3 4 5 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 1 3 4 6 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 1 3 5 6 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock21 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block21 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 1 4 0 1 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 1 4 0 2 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 1 4 0 3 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 1 4 0 4 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 1 4 0 5 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 1 4 0 6 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 1 4 1 2 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 1 4 1 3 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 1 4 1 4 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 1 4 1 5 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 1 4 1 6 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 1 4 2 3 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 1 4 2 4 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 1 4 2 5 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 1 4 2 6 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 1 4 3 4 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 1 4 3 5 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 1 4 3 6 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 1 4 4 5 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 1 4 4 6 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 1 4 5 6 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 1 5 0 1 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 1 5 0 2 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 1 5 0 3 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 1 5 0 4 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 1 5 0 5 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 1 5 0 6 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 1 5 1 2 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 1 5 1 3 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 1 5 1 4 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 1 5 1 5 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 1 5 1 6 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock22 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block22 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 1 5 2 3 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 1 5 2 4 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 1 5 2 5 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 1 5 2 6 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 1 5 3 4 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 1 5 3 5 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 1 5 3 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 1 5 4 5 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 1 5 4 6 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 1 5 5 6 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 1 6 0 1 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 1 6 0 2 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 1 6 0 3 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 1 6 0 4 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 1 6 0 5 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 1 6 0 6 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 1 6 1 2 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 1 6 1 3 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 1 6 1 4 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 1 6 1 5 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 1 6 1 6 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 1 6 2 3 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 1 6 2 4 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 1 6 2 5 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 1 6 2 6 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 1 6 3 4 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 1 6 3 5 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 1 6 3 6 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 1 6 4 5 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 1 6 4 6 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 1 6 5 6 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 2 3 0 1 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock23 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block23 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 2 3 0 2 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 2 3 0 3 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 2 3 0 4 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 2 3 0 5 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 2 3 0 6 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 2 3 1 2 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 2 3 1 3 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 2 3 1 4 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 2 3 1 5 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 2 3 1 6 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 2 3 2 3 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 2 3 2 4 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 2 3 2 5 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 2 3 2 6 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 2 3 3 4 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 2 3 3 5 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 2 3 3 6 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 2 3 4 5 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 2 3 4 6 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 2 3 5 6 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 2 4 0 1 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 2 4 0 2 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 2 4 0 3 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 2 4 0 4 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 2 4 0 5 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 2 4 0 6 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 2 4 1 2 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 2 4 1 3 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 2 4 1 4 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 2 4 1 5 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 2 4 1 6 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 2 4 2 3 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock24 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block24 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 2 4 2 4 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 2 4 2 5 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 2 4 2 6 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 2 4 3 4 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 2 4 3 5 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 2 4 3 6 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 2 4 4 5 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 2 4 4 6 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 2 4 5 6 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 2 5 0 1 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 2 5 0 2 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 2 5 0 3 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 2 5 0 4 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 2 5 0 5 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 2 5 0 6 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 2 5 1 2 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 2 5 1 3 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 2 5 1 4 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 2 5 1 5 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 2 5 1 6 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 2 5 2 3 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 2 5 2 4 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 2 5 2 5 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 2 5 2 6 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 2 5 3 4 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 2 5 3 5 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 2 5 3 6 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 2 5 4 5 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 2 5 4 6 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 2 5 5 6 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 2 6 0 1 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 2 6 0 2 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock25 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block25 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 2 6 0 3 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 2 6 0 4 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 2 6 0 5 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 2 6 0 6 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 2 6 1 2 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 2 6 1 3 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 2 6 1 4 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 2 6 1 5 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 2 6 1 6 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 2 6 2 3 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 2 6 2 4 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 2 6 2 5 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 2 6 2 6 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 2 6 3 4 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 2 6 3 5 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 2 6 3 6 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 2 6 4 5 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 2 6 4 6 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 2 6 5 6 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 3 4 0 1 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 3 4 0 2 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 3 4 0 3 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 3 4 0 4 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 3 4 0 5 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 3 4 0 6 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 3 4 1 2 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 3 4 1 3 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 3 4 1 4 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 3 4 1 5 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 3 4 1 6 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 3 4 2 3 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 3 4 2 4 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock26 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block26 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 3 4 2 5 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 3 4 2 6 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 3 4 3 4 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 3 4 3 5 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 3 4 3 6 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 3 4 4 5 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 3 4 4 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 3 4 5 6 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 3 5 0 1 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 3 5 0 2 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 3 5 0 3 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 3 5 0 4 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 3 5 0 5 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 3 5 0 6 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 3 5 1 2 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 3 5 1 3 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 3 5 1 4 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 3 5 1 5 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 3 5 1 6 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 3 5 2 3 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 3 5 2 4 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 3 5 2 5 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 3 5 2 6 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 3 5 3 4 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 3 5 3 5 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 3 5 3 6 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 3 5 4 5 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 3 5 4 6 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 3 5 5 6 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 3 6 0 1 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 3 6 0 2 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 3 6 0 3 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock27 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block27 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 3 6 0 4 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 3 6 0 5 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 3 6 0 6 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 3 6 1 2 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 3 6 1 3 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 3 6 1 4 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 3 6 1 5 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 3 6 1 6 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 3 6 2 3 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 3 6 2 4 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 3 6 2 5 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 3 6 2 6 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 3 6 3 4 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 3 6 3 5 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 3 6 3 6 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 3 6 4 5 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 3 6 4 6 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 3 6 5 6 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 4 5 0 1 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 4 5 0 2 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 4 5 0 3 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 4 5 0 4 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 4 5 0 5 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 4 5 0 6 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 4 5 1 2 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 4 5 1 3 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 4 5 1 4 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 4 5 1 5 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 4 5 1 6 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 4 5 2 3 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 4 5 2 4 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 4 5 2 5 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock28 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block28 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 4 5 2 6 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 4 5 3 4 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 4 5 3 5 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 4 5 3 6 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 4 5 4 5 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 4 5 4 6 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 4 5 5 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 4 6 0 1 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 4 6 0 2 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 4 6 0 3 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 4 6 0 4 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 4 6 0 5 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 4 6 0 6 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 4 6 1 2 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 4 6 1 3 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 4 6 1 4 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 4 6 1 5 (by decide) (by decide)
  | 17 => by
    exact geoMonge x hp ord 4 6 1 6 (by decide) (by decide)
  | 18 => by
    exact geoMonge x hp ord 4 6 2 3 (by decide) (by decide)
  | 19 => by
    exact geoMonge x hp ord 4 6 2 4 (by decide) (by decide)
  | 20 => by
    exact geoMonge x hp ord 4 6 2 5 (by decide) (by decide)
  | 21 => by
    exact geoMonge x hp ord 4 6 2 6 (by decide) (by decide)
  | 22 => by
    exact geoMonge x hp ord 4 6 3 4 (by decide) (by decide)
  | 23 => by
    exact geoMonge x hp ord 4 6 3 5 (by decide) (by decide)
  | 24 => by
    exact geoMonge x hp ord 4 6 3 6 (by decide) (by decide)
  | 25 => by
    exact geoMonge x hp ord 4 6 4 5 (by decide) (by decide)
  | 26 => by
    exact geoMonge x hp ord 4 6 4 6 (by decide) (by decide)
  | 27 => by
    exact geoMonge x hp ord 4 6 5 6 (by decide) (by decide)
  | 28 => by
    exact geoMonge x hp ord 5 6 0 1 (by decide) (by decide)
  | 29 => by
    exact geoMonge x hp ord 5 6 0 2 (by decide) (by decide)
  | 30 => by
    exact geoMonge x hp ord 5 6 0 3 (by decide) (by decide)
  | 31 => by
    exact geoMonge x hp ord 5 6 0 4 (by decide) (by decide)
  | _ + 32 => trivial
private theorem validBlock29 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block29 (realVars x) j
  | 0 => by
    exact geoMonge x hp ord 5 6 0 5 (by decide) (by decide)
  | 1 => by
    exact geoMonge x hp ord 5 6 0 6 (by decide) (by decide)
  | 2 => by
    exact geoMonge x hp ord 5 6 1 2 (by decide) (by decide)
  | 3 => by
    exact geoMonge x hp ord 5 6 1 3 (by decide) (by decide)
  | 4 => by
    exact geoMonge x hp ord 5 6 1 4 (by decide) (by decide)
  | 5 => by
    exact geoMonge x hp ord 5 6 1 5 (by decide) (by decide)
  | 6 => by
    exact geoMonge x hp ord 5 6 1 6 (by decide) (by decide)
  | 7 => by
    exact geoMonge x hp ord 5 6 2 3 (by decide) (by decide)
  | 8 => by
    exact geoMonge x hp ord 5 6 2 4 (by decide) (by decide)
  | 9 => by
    exact geoMonge x hp ord 5 6 2 5 (by decide) (by decide)
  | 10 => by
    exact geoMonge x hp ord 5 6 2 6 (by decide) (by decide)
  | 11 => by
    exact geoMonge x hp ord 5 6 3 4 (by decide) (by decide)
  | 12 => by
    exact geoMonge x hp ord 5 6 3 5 (by decide) (by decide)
  | 13 => by
    exact geoMonge x hp ord 5 6 3 6 (by decide) (by decide)
  | 14 => by
    exact geoMonge x hp ord 5 6 4 5 (by decide) (by decide)
  | 15 => by
    exact geoMonge x hp ord 5 6 4 6 (by decide) (by decide)
  | 16 => by
    exact geoMonge x hp ord 5 6 5 6 (by decide) (by decide)
  | 17 => by
    exact geoInc x hp ord (show (0 : Fin 7) < 1 by decide)
  | 18 => by
    exact geoInc x hp ord (show (1 : Fin 7) < 2 by decide)
  | 19 => by
    exact geoInc x hp ord (show (2 : Fin 7) < 3 by decide)
  | 20 => by
    exact geoInc x hp ord (show (3 : Fin 7) < 4 by decide)
  | 21 => by
    exact geoInc x hp ord (show (4 : Fin 7) < 5 by decide)
  | 22 => by
    exact geoInc x hp ord (show (5 : Fin 7) < 6 by decide)
  | 23 => by
    exact four0123 matched
  | 24 => by
    exact four0124 matched
  | 25 => by
    exact four0125 matched
  | 26 => by
    exact four0126 matched
  | 27 => by
    exact four0134 matched
  | 28 => by
    exact four0135 matched
  | 29 => by
    exact four0136 matched
  | 30 => by
    exact four0145 matched
  | 31 => by
    exact four0146 matched
  | _ + 32 => trivial
private theorem validBlock30 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (matched : Matches x 34352390144) :
    ∀ j, block30 (realVars x) j
  | 0 => by
    exact four0156 matched
  | 1 => by
    exact four0234 matched
  | 2 => by
    exact four0235 matched
  | 3 => by
    exact four0236 matched
  | 4 => by
    exact four0245 matched
  | 5 => by
    exact four0246 matched
  | 6 => by
    exact four0256 matched
  | 7 => by
    exact four0345 matched
  | 8 => by
    exact four0346 matched
  | 9 => by
    exact four0356 matched
  | 10 => by
    exact four0456 matched
  | 11 => by
    exact four1234 matched
  | 12 => by
    exact four1235 matched
  | 13 => by
    exact four1236 matched
  | 14 => by
    exact four1245 matched
  | 15 => by
    exact four1246 matched
  | 16 => by
    exact four1256 matched
  | 17 => by
    exact four1345 matched
  | 18 => by
    exact four1346 matched
  | 19 => by
    exact four1356 matched
  | 20 => by
    exact four1456 matched
  | 21 => by
    exact four2345 matched
  | 22 => by
    exact four2346 matched
  | 23 => by
    exact four2356 matched
  | 24 => by
    exact four2456 matched
  | 25 => by
    exact four3456 matched
  | 26 => by
    exact (geoSwap x hp ord 0 1 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 1 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 1 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 1 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 1 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 1 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock31 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block31 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 1 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 1 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 1 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 1 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 1 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 1 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 1 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 1 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 1 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 1 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 1 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 1 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 1 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 1 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 1 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 1 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 1 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 1 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 1 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 1 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 1 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 1 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 1 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 1 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 1 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 1 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 1 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 1 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 1 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 1 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 1 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 1 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock32 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block32 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 1 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 1 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 1 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 1 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 1 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 1 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 1 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 1 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 1 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 1 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 1 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 1 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 1 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 1 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 1 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 1 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 1 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 1 6 6 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 2 0 0 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 2 0 0 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 2 0 1 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 2 0 1 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 2 0 2 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 2 0 2 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 2 0 3 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 2 0 3 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 2 0 4 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 2 0 4 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 2 0 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 2 0 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 2 0 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 2 0 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock33 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block33 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 2 1 1 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 2 1 1 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 2 1 2 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 2 1 2 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 2 1 3 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 2 1 3 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 2 1 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 2 1 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 2 1 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 2 1 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 2 1 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 2 1 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 2 2 2 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 2 2 2 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 2 2 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 2 2 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 2 2 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 2 2 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 2 2 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 2 2 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 2 2 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 2 2 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 2 3 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 2 3 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 2 3 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 2 3 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 2 3 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 2 3 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 2 3 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 2 3 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 2 4 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 2 4 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock34 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block34 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 2 4 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 2 4 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 2 4 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 2 4 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 2 5 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 2 5 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 2 5 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 2 5 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 2 6 6 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 2 6 6 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 3 0 0 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 3 0 0 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 3 0 1 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 3 0 1 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 3 0 2 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 3 0 2 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 3 0 3 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 3 0 3 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 3 0 4 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 3 0 4 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 3 0 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 3 0 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 3 0 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 3 0 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 3 1 1 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 3 1 1 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 3 1 2 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 3 1 2 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 3 1 3 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 3 1 3 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 3 1 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 3 1 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock35 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block35 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 3 1 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 3 1 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 3 1 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 3 1 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 3 2 2 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 3 2 2 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 3 2 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 3 2 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 3 2 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 3 2 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 3 2 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 3 2 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 3 2 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 3 2 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 3 3 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 3 3 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 3 3 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 3 3 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 3 3 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 3 3 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 3 3 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 3 3 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 3 4 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 3 4 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 3 4 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 3 4 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 3 4 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 3 4 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 3 5 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 3 5 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 3 5 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 3 5 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock36 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block36 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 3 6 6 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 3 6 6 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 4 0 0 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 4 0 0 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 4 0 1 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 4 0 1 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 4 0 2 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 4 0 2 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 4 0 3 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 4 0 3 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 4 0 4 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 4 0 4 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 4 0 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 4 0 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 4 0 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 4 0 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 4 1 1 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 4 1 1 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 4 1 2 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 4 1 2 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 4 1 3 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 4 1 3 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 4 1 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 4 1 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 4 1 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 4 1 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 4 1 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 4 1 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 4 2 2 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 4 2 2 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 4 2 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 4 2 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock37 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block37 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 4 2 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 4 2 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 4 2 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 4 2 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 4 2 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 4 2 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 4 3 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 4 3 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 4 3 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 4 3 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 4 3 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 4 3 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 4 3 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 4 3 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 4 4 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 4 4 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 4 4 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 4 4 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 4 4 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 4 4 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 4 5 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 4 5 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 4 5 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 4 5 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 4 6 6 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 4 6 6 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 5 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 5 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 5 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 5 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 5 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 5 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock38 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block38 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 5 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 5 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 5 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 5 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 5 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 5 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 5 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 5 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 5 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 5 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 5 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 5 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 5 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 5 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 5 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 5 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 5 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 5 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 5 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 5 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 5 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 5 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 5 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 5 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 5 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 5 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 5 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 5 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 5 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 5 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 5 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 5 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock39 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block39 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 5 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 5 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 5 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 5 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 5 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 5 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 5 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 5 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 5 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 5 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 5 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 5 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 5 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 5 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 5 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 5 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 5 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 5 6 6 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 6 0 0 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 6 0 0 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 6 0 1 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 6 0 1 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 6 0 2 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 6 0 2 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 6 0 3 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 6 0 3 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 6 0 4 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 6 0 4 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 6 0 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 6 0 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 6 0 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 6 0 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock40 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block40 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 6 1 1 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 6 1 1 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 6 1 2 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 6 1 2 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 6 1 3 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 6 1 3 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 6 1 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 6 1 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 6 1 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 6 1 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 0 6 1 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 0 6 1 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 0 6 2 2 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 0 6 2 2 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 0 6 2 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 0 6 2 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 0 6 2 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 0 6 2 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 0 6 2 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 0 6 2 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 0 6 2 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 0 6 2 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 0 6 3 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 0 6 3 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 0 6 3 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 0 6 3 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 0 6 3 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 0 6 3 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 0 6 3 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 0 6 3 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 0 6 4 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 0 6 4 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock41 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block41 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 0 6 4 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 0 6 4 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 0 6 4 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 0 6 4 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 0 6 5 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 0 6 5 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 0 6 5 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 0 6 5 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 0 6 6 6 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 0 6 6 6 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 2 0 0 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 2 0 0 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 2 0 1 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 2 0 1 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 2 0 2 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 2 0 2 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 2 0 3 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 2 0 3 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 2 0 4 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 2 0 4 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 2 0 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 2 0 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 2 0 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 2 0 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 2 1 1 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 2 1 1 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 2 1 2 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 2 1 2 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 2 1 3 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 2 1 3 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 2 1 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 2 1 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock42 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block42 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 2 1 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 2 1 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 2 1 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 2 1 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 2 2 2 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 2 2 2 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 2 2 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 2 2 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 2 2 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 2 2 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 2 2 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 2 2 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 2 2 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 2 2 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 2 3 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 2 3 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 2 3 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 2 3 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 2 3 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 2 3 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 2 3 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 2 3 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 2 4 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 2 4 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 2 4 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 2 4 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 2 4 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 2 4 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 2 5 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 2 5 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 2 5 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 2 5 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock43 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block43 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 2 6 6 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 2 6 6 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 3 0 0 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 3 0 0 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 3 0 1 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 3 0 1 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 3 0 2 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 3 0 2 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 3 0 3 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 3 0 3 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 3 0 4 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 3 0 4 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 3 0 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 3 0 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 3 0 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 3 0 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 3 1 1 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 3 1 1 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 3 1 2 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 3 1 2 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 3 1 3 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 3 1 3 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 3 1 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 3 1 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 3 1 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 3 1 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 3 1 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 3 1 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 3 2 2 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 3 2 2 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 3 2 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 3 2 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock44 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block44 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 3 2 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 3 2 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 3 2 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 3 2 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 3 2 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 3 2 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 3 3 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 3 3 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 3 3 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 3 3 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 3 3 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 3 3 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 3 3 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 3 3 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 3 4 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 3 4 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 3 4 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 3 4 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 3 4 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 3 4 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 3 5 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 3 5 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 3 5 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 3 5 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 3 6 6 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 3 6 6 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 4 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 4 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 4 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 4 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 4 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 4 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock45 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block45 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 4 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 4 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 4 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 4 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 4 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 4 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 4 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 4 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 4 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 4 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 4 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 4 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 4 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 4 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 4 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 4 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 4 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 4 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 4 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 4 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 4 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 4 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 4 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 4 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 4 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 4 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 4 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 4 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 4 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 4 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 4 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 4 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock46 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block46 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 4 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 4 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 4 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 4 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 4 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 4 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 4 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 4 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 4 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 4 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 4 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 4 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 4 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 4 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 4 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 4 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 4 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 4 6 6 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 5 0 0 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 5 0 0 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 5 0 1 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 5 0 1 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 5 0 2 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 5 0 2 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 5 0 3 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 5 0 3 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 5 0 4 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 5 0 4 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 5 0 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 5 0 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 5 0 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 5 0 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock47 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block47 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 5 1 1 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 5 1 1 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 5 1 2 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 5 1 2 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 5 1 3 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 5 1 3 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 5 1 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 5 1 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 5 1 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 5 1 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 5 1 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 5 1 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 5 2 2 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 5 2 2 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 5 2 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 5 2 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 5 2 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 5 2 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 5 2 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 5 2 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 5 2 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 5 2 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 5 3 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 5 3 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 5 3 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 5 3 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 5 3 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 5 3 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 5 3 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 5 3 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 5 4 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 5 4 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock48 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block48 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 5 4 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 5 4 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 5 4 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 5 4 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 5 5 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 5 5 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 5 5 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 5 5 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 5 6 6 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 5 6 6 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 6 0 0 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 6 0 0 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 6 0 1 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 6 0 1 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 6 0 2 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 6 0 2 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 6 0 3 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 6 0 3 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 6 0 4 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 6 0 4 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 6 0 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 6 0 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 6 0 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 6 0 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 6 1 1 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 6 1 1 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 6 1 2 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 6 1 2 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 6 1 3 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 6 1 3 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 6 1 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 6 1 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock49 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block49 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 6 1 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 6 1 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 1 6 1 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 1 6 1 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 1 6 2 2 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 1 6 2 2 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 1 6 2 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 1 6 2 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 1 6 2 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 1 6 2 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 1 6 2 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 1 6 2 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 1 6 2 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 1 6 2 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 1 6 3 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 1 6 3 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 1 6 3 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 1 6 3 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 1 6 3 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 1 6 3 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 1 6 3 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 1 6 3 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 1 6 4 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 1 6 4 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 1 6 4 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 1 6 4 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 1 6 4 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 1 6 4 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 1 6 5 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 1 6 5 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 1 6 5 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 1 6 5 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock50 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block50 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 1 6 6 6 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 1 6 6 6 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 3 0 0 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 3 0 0 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 3 0 1 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 3 0 1 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 3 0 2 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 3 0 2 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 3 0 3 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 3 0 3 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 3 0 4 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 3 0 4 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 3 0 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 3 0 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 3 0 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 3 0 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 3 1 1 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 3 1 1 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 3 1 2 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 3 1 2 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 3 1 3 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 3 1 3 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 3 1 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 3 1 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 3 1 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 3 1 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 3 1 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 3 1 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 3 2 2 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 3 2 2 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 3 2 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 3 2 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock51 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block51 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 3 2 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 3 2 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 3 2 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 3 2 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 3 2 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 3 2 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 3 3 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 3 3 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 3 3 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 3 3 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 3 3 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 3 3 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 3 3 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 3 3 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 3 4 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 3 4 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 3 4 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 3 4 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 3 4 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 3 4 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 3 5 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 3 5 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 3 5 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 3 5 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 3 6 6 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 3 6 6 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 4 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 4 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 4 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 4 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 4 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 4 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock52 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block52 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 4 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 4 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 4 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 4 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 4 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 4 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 4 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 4 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 4 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 4 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 4 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 4 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 4 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 4 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 4 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 4 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 4 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 4 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 4 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 4 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 4 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 4 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 4 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 4 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 4 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 4 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 4 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 4 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 4 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 4 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 4 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 4 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock53 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block53 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 4 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 4 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 4 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 4 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 4 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 4 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 4 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 4 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 4 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 4 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 4 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 4 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 4 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 4 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 4 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 4 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 4 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 4 6 6 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 5 0 0 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 5 0 0 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 5 0 1 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 5 0 1 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 5 0 2 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 5 0 2 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 5 0 3 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 5 0 3 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 5 0 4 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 5 0 4 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 5 0 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 5 0 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 5 0 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 5 0 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock54 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block54 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 5 1 1 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 5 1 1 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 5 1 2 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 5 1 2 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 5 1 3 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 5 1 3 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 5 1 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 5 1 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 5 1 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 5 1 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 5 1 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 5 1 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 5 2 2 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 5 2 2 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 5 2 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 5 2 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 5 2 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 5 2 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 5 2 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 5 2 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 5 2 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 5 2 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 5 3 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 5 3 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 5 3 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 5 3 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 5 3 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 5 3 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 5 3 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 5 3 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 5 4 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 5 4 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock55 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block55 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 5 4 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 5 4 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 5 4 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 5 4 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 5 5 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 5 5 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 5 5 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 5 5 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 5 6 6 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 5 6 6 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 6 0 0 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 6 0 0 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 6 0 1 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 6 0 1 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 6 0 2 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 6 0 2 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 6 0 3 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 6 0 3 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 6 0 4 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 6 0 4 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 6 0 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 6 0 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 6 0 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 6 0 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 6 1 1 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 6 1 1 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 6 1 2 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 6 1 2 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 6 1 3 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 6 1 3 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 6 1 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 6 1 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock56 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block56 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 6 1 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 6 1 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 2 6 1 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 2 6 1 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 2 6 2 2 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 2 6 2 2 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 2 6 2 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 2 6 2 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 2 6 2 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 2 6 2 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 2 6 2 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 2 6 2 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 2 6 2 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 2 6 2 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 2 6 3 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 2 6 3 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 2 6 3 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 2 6 3 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 2 6 3 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 2 6 3 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 2 6 3 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 2 6 3 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 2 6 4 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 2 6 4 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 2 6 4 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 2 6 4 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 2 6 4 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 2 6 4 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 2 6 5 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 2 6 5 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 2 6 5 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 2 6 5 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock57 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block57 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 2 6 6 6 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 2 6 6 6 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 4 0 0 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 4 0 0 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 4 0 1 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 4 0 1 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 4 0 2 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 4 0 2 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 4 0 3 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 4 0 3 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 3 4 0 4 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 3 4 0 4 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 3 4 0 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 3 4 0 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 3 4 0 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 3 4 0 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 3 4 1 1 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 3 4 1 1 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 3 4 1 2 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 3 4 1 2 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 3 4 1 3 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 3 4 1 3 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 3 4 1 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 3 4 1 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 3 4 1 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 3 4 1 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 3 4 1 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 3 4 1 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 3 4 2 2 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 3 4 2 2 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 3 4 2 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 3 4 2 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock58 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block58 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 3 4 2 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 3 4 2 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 4 2 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 4 2 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 4 2 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 4 2 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 4 3 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 4 3 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 4 3 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 4 3 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 3 4 3 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 3 4 3 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 3 4 3 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 3 4 3 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 3 4 4 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 3 4 4 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 3 4 4 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 3 4 4 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 3 4 4 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 3 4 4 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 3 4 5 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 3 4 5 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 3 4 5 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 3 4 5 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 3 4 6 6 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 3 4 6 6 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 3 5 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 3 5 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 3 5 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 3 5 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 3 5 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 3 5 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock59 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block59 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 3 5 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 3 5 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 5 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 5 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 5 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 5 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 5 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 5 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 5 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 5 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 3 5 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 3 5 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 3 5 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 3 5 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 3 5 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 3 5 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 3 5 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 3 5 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 3 5 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 3 5 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 3 5 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 3 5 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 3 5 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 3 5 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 3 5 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 3 5 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 3 5 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 3 5 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 3 5 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 3 5 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 3 5 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 3 5 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock60 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block60 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 3 5 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 3 5 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 5 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 5 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 5 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 5 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 5 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 5 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 5 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 5 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 3 5 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 3 5 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 3 5 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 3 5 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 3 5 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 3 5 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 3 5 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 3 5 6 6 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 3 6 0 0 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 3 6 0 0 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 3 6 0 1 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 3 6 0 1 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 3 6 0 2 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 3 6 0 2 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 3 6 0 3 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 3 6 0 3 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 3 6 0 4 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 3 6 0 4 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 3 6 0 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 3 6 0 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 3 6 0 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 3 6 0 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock61 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block61 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 3 6 1 1 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 3 6 1 1 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 6 1 2 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 6 1 2 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 6 1 3 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 6 1 3 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 6 1 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 6 1 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 6 1 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 6 1 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 3 6 1 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 3 6 1 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 3 6 2 2 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 3 6 2 2 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 3 6 2 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 3 6 2 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 3 6 2 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 3 6 2 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 3 6 2 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 3 6 2 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 3 6 2 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 3 6 2 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 3 6 3 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 3 6 3 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 3 6 3 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 3 6 3 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 3 6 3 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 3 6 3 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 3 6 3 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 3 6 3 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 3 6 4 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 3 6 4 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock62 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block62 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 3 6 4 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 3 6 4 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 3 6 4 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 3 6 4 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 3 6 5 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 3 6 5 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 3 6 5 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 3 6 5 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 3 6 6 6 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 3 6 6 6 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 4 5 0 0 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 4 5 0 0 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 4 5 0 1 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 4 5 0 1 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 4 5 0 2 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 4 5 0 2 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 4 5 0 3 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 4 5 0 3 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 4 5 0 4 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 4 5 0 4 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 4 5 0 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 4 5 0 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 4 5 0 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 4 5 0 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 4 5 1 1 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 4 5 1 1 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 4 5 1 2 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 4 5 1 2 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 4 5 1 3 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 4 5 1 3 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 4 5 1 4 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 4 5 1 4 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock63 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block63 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 4 5 1 5 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 4 5 1 5 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 4 5 1 6 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 4 5 1 6 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 4 5 2 2 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 4 5 2 2 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 4 5 2 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 4 5 2 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 4 5 2 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 4 5 2 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 4 5 2 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 4 5 2 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 4 5 2 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 4 5 2 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 4 5 3 3 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 4 5 3 3 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 4 5 3 4 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 4 5 3 4 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 4 5 3 5 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 4 5 3 5 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 4 5 3 6 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 4 5 3 6 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 4 5 4 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 4 5 4 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 4 5 4 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 4 5 4 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 4 5 4 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 4 5 4 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 4 5 5 5 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 4 5 5 5 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 4 5 5 6 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 4 5 5 6 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock64 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block64 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 4 5 6 6 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 4 5 6 6 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 4 6 0 0 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 4 6 0 0 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 4 6 0 1 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 4 6 0 1 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 4 6 0 2 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 4 6 0 2 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 4 6 0 3 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 4 6 0 3 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 4 6 0 4 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 4 6 0 4 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 4 6 0 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 4 6 0 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 4 6 0 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 4 6 0 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 4 6 1 1 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 4 6 1 1 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 4 6 1 2 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 4 6 1 2 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 4 6 1 3 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 4 6 1 3 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 4 6 1 4 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 4 6 1 4 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 4 6 1 5 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 4 6 1 5 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 4 6 1 6 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 4 6 1 6 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 4 6 2 2 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 4 6 2 2 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 4 6 2 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 4 6 2 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock65 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block65 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 4 6 2 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 4 6 2 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 4 6 2 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 4 6 2 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 4 6 2 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 4 6 2 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 4 6 3 3 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 4 6 3 3 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 4 6 3 4 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 4 6 3 4 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 4 6 3 5 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 4 6 3 5 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 4 6 3 6 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 4 6 3 6 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 4 6 4 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 4 6 4 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 4 6 4 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 4 6 4 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 4 6 4 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 4 6 4 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 4 6 5 5 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 4 6 5 5 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 4 6 5 6 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 4 6 5 6 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 4 6 6 6 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 4 6 6 6 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 5 6 0 0 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 5 6 0 0 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 5 6 0 1 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 5 6 0 1 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 5 6 0 2 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 5 6 0 2 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock66 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) :
    ∀ j, block66 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 5 6 0 3 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 5 6 0 3 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 5 6 0 4 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 5 6 0 4 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 5 6 0 5 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 5 6 0 5 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 5 6 0 6 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 5 6 0 6 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 5 6 1 1 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 5 6 1 1 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 5 6 1 2 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 5 6 1 2 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 5 6 1 3 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 5 6 1 3 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 5 6 1 4 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 5 6 1 4 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 5 6 1 5 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 5 6 1 5 (by decide)).2
  | 18 => by
    exact (geoSwap x hp ord 5 6 1 6 (by decide)).1
  | 19 => by
    exact (geoSwap x hp ord 5 6 1 6 (by decide)).2
  | 20 => by
    exact (geoSwap x hp ord 5 6 2 2 (by decide)).1
  | 21 => by
    exact (geoSwap x hp ord 5 6 2 2 (by decide)).2
  | 22 => by
    exact (geoSwap x hp ord 5 6 2 3 (by decide)).1
  | 23 => by
    exact (geoSwap x hp ord 5 6 2 3 (by decide)).2
  | 24 => by
    exact (geoSwap x hp ord 5 6 2 4 (by decide)).1
  | 25 => by
    exact (geoSwap x hp ord 5 6 2 4 (by decide)).2
  | 26 => by
    exact (geoSwap x hp ord 5 6 2 5 (by decide)).1
  | 27 => by
    exact (geoSwap x hp ord 5 6 2 5 (by decide)).2
  | 28 => by
    exact (geoSwap x hp ord 5 6 2 6 (by decide)).1
  | 29 => by
    exact (geoSwap x hp ord 5 6 2 6 (by decide)).2
  | 30 => by
    exact (geoSwap x hp ord 5 6 3 3 (by decide)).1
  | 31 => by
    exact (geoSwap x hp ord 5 6 3 3 (by decide)).2
  | _ + 32 => trivial
private theorem validBlock67 (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x) (windows : Windows (realVars x)) :
    ∀ j, block67 (realVars x) j
  | 0 => by
    exact (geoSwap x hp ord 5 6 3 4 (by decide)).1
  | 1 => by
    exact (geoSwap x hp ord 5 6 3 4 (by decide)).2
  | 2 => by
    exact (geoSwap x hp ord 5 6 3 5 (by decide)).1
  | 3 => by
    exact (geoSwap x hp ord 5 6 3 5 (by decide)).2
  | 4 => by
    exact (geoSwap x hp ord 5 6 3 6 (by decide)).1
  | 5 => by
    exact (geoSwap x hp ord 5 6 3 6 (by decide)).2
  | 6 => by
    exact (geoSwap x hp ord 5 6 4 4 (by decide)).1
  | 7 => by
    exact (geoSwap x hp ord 5 6 4 4 (by decide)).2
  | 8 => by
    exact (geoSwap x hp ord 5 6 4 5 (by decide)).1
  | 9 => by
    exact (geoSwap x hp ord 5 6 4 5 (by decide)).2
  | 10 => by
    exact (geoSwap x hp ord 5 6 4 6 (by decide)).1
  | 11 => by
    exact (geoSwap x hp ord 5 6 4 6 (by decide)).2
  | 12 => by
    exact (geoSwap x hp ord 5 6 5 5 (by decide)).1
  | 13 => by
    exact (geoSwap x hp ord 5 6 5 5 (by decide)).2
  | 14 => by
    exact (geoSwap x hp ord 5 6 5 6 (by decide)).1
  | 15 => by
    exact (geoSwap x hp ord 5 6 5 6 (by decide)).2
  | 16 => by
    exact (geoSwap x hp ord 5 6 6 6 (by decide)).1
  | 17 => by
    exact (geoSwap x hp ord 5 6 6 6 (by decide)).2
  | 18 => by
    exact windows 0
  | 19 => by
    exact windows 1
  | 20 => by
    exact windows 2
  | 21 => by
    exact windows 3
  | 22 => by
    exact windows 4
  | 23 => by
    exact windows 5
  | 24 => by
    exact windows 6
  | 25 => by
    exact windows 7
  | 26 => by
    exact windows 8
  | 27 => by
    exact windows 9
  | 28 => by
    exact windows 10
  | 29 => by
    exact windows 11
  | 30 => by
    exact windows 12
  | 31 => by
    exact windows 13
  | _ + 32 => trivial
private theorem validBlock68 (x : Fin 7 → ℝ) (windows : Windows (realVars x)) :
    ∀ j, block68 (realVars x) j
  | 0 => by
    exact windows 14
  | 1 => by
    exact windows 15
  | 2 => by
    exact windows 16
  | 3 => by
    exact windows 17
  | 4 => by
    exact windows 18
  | 5 => by
    exact windows 19
  | 6 => by
    exact windows 20
  | _ + 7 => trivial
theorem all_inputs (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (ord : StrictMono x)
    (matched : Matches x 34352390144) (windows : Windows (realVars x)) : ∀ j, Input (realVars x) j := by
  intro j
  unfold Input
  generalize j/32 = n
  match n with
  | 0 => exact validBlock0 x hp ord matched _
  | 1 => exact validBlock1 x hp ord matched _
  | 2 => exact validBlock2 x hp ord matched _
  | 3 => exact validBlock3 x hp ord matched _
  | 4 => exact validBlock4 x hp ord matched _
  | 5 => exact validBlock5 x hp ord matched _
  | 6 => exact validBlock6 x hp ord matched _
  | 7 => exact validBlock7 x hp ord matched _
  | 8 => exact validBlock8 x hp ord matched _
  | 9 => exact validBlock9 x hp ord matched _
  | 10 => exact validBlock10 x hp ord matched _
  | 11 => exact validBlock11 x hp ord matched _
  | 12 => exact validBlock12 x hp ord matched _
  | 13 => exact validBlock13 x hp ord matched _
  | 14 => exact validBlock14 x hp ord matched _
  | 15 => exact validBlock15 x hp ord matched _
  | 16 => exact validBlock16 x hp ord _
  | 17 => exact validBlock17 x hp ord _
  | 18 => exact validBlock18 x hp ord _
  | 19 => exact validBlock19 x hp ord _
  | 20 => exact validBlock20 x hp ord _
  | 21 => exact validBlock21 x hp ord _
  | 22 => exact validBlock22 x hp ord _
  | 23 => exact validBlock23 x hp ord _
  | 24 => exact validBlock24 x hp ord _
  | 25 => exact validBlock25 x hp ord _
  | 26 => exact validBlock26 x hp ord _
  | 27 => exact validBlock27 x hp ord _
  | 28 => exact validBlock28 x hp ord _
  | 29 => exact validBlock29 x hp ord matched _
  | 30 => exact validBlock30 x hp ord matched _
  | 31 => exact validBlock31 x hp ord _
  | 32 => exact validBlock32 x hp ord _
  | 33 => exact validBlock33 x hp ord _
  | 34 => exact validBlock34 x hp ord _
  | 35 => exact validBlock35 x hp ord _
  | 36 => exact validBlock36 x hp ord _
  | 37 => exact validBlock37 x hp ord _
  | 38 => exact validBlock38 x hp ord _
  | 39 => exact validBlock39 x hp ord _
  | 40 => exact validBlock40 x hp ord _
  | 41 => exact validBlock41 x hp ord _
  | 42 => exact validBlock42 x hp ord _
  | 43 => exact validBlock43 x hp ord _
  | 44 => exact validBlock44 x hp ord _
  | 45 => exact validBlock45 x hp ord _
  | 46 => exact validBlock46 x hp ord _
  | 47 => exact validBlock47 x hp ord _
  | 48 => exact validBlock48 x hp ord _
  | 49 => exact validBlock49 x hp ord _
  | 50 => exact validBlock50 x hp ord _
  | 51 => exact validBlock51 x hp ord _
  | 52 => exact validBlock52 x hp ord _
  | 53 => exact validBlock53 x hp ord _
  | 54 => exact validBlock54 x hp ord _
  | 55 => exact validBlock55 x hp ord _
  | 56 => exact validBlock56 x hp ord _
  | 57 => exact validBlock57 x hp ord _
  | 58 => exact validBlock58 x hp ord _
  | 59 => exact validBlock59 x hp ord _
  | 60 => exact validBlock60 x hp ord _
  | 61 => exact validBlock61 x hp ord _
  | 62 => exact validBlock62 x hp ord _
  | 63 => exact validBlock63 x hp ord _
  | 64 => exact validBlock64 x hp ord _
  | 65 => exact validBlock65 x hp ord _
  | 66 => exact validBlock66 x hp ord _
  | 67 => exact validBlock67 x hp ord windows _
  | 68 => exact validBlock68 x windows _
  | _ + 69 => trivial

end E827Hard.M34352390144
