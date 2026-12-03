module

public import Proof.E827UpperHardReal

@[expose] public section

/-! Sorted triangle indices and shared geometric premises for all residual chambers. -/

namespace E827Hard

open E827.SignPatterns

theorem symmetricW (v : Vars) (i j : Fin 7) : W v i j = W v j i := by
  have h : ∀ i j : Fin 7, pairSlot i j = pairSlot j i := by decide
  exact congrArg v (h i j)

def sortedTriple (a b c : Fin 7) : Fin 7 × Fin 7 × Fin 7 :=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

def T (v : Vars) (a b c : Fin 7) :=
  let t := sortedTriple a b c
  S v t.1 t.2.1 t.2.2

theorem T_eq (v : Vars) (a b c : Fin 7) : T v a b c = S v a b c := by
  unfold T sortedTriple
  split_ifs <;> simp only [S,symmetricW,add_comm,add_left_comm,add_assoc]

theorem t_perm (v : Vars) (a b c : Fin 7) : T v a b c = T v b c a := by
  simp only [T_eq,S,symmetricW,add_comm,add_left_comm,add_assoc]

theorem geoSwap (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (hm : StrictMono x)
    (u v a b : Fin 7) (h : u < v) :
    (T (realVars x) u a b < T (realVars x) v a b ↔
      0 < L (realVars x) v + L (realVars x) u + L (realVars x) a + L (realVars x) b) ∧
    (T (realVars x) u a b = T (realVars x) v a b ↔
      L (realVars x) v + L (realVars x) u + L (realVars x) a + L (realVars x) b = 0) := by
  rw [t_perm _ u a b, t_perm _ v a b, T_eq, T_eq, coordS, coordS]
  simpa only [coordL, add_comm (RealModel.L x v) (RealModel.L x u)] using
    RealModel.shared_edge x hp hm a b u v h

theorem geoSwap_negative (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (hm : StrictMono x)
    (u v a b : Fin 7) (h : u < v)
    (hs : L (realVars x) v + L (realVars x) u + L (realVars x) a + L (realVars x) b < 0) :
    T (realVars x) v a b < T (realVars x) u a b := by
  have hh := geoSwap x hp hm u v a b h
  exact lt_of_le_of_ne (le_of_not_gt (fun ht => (hh.1.mp ht).asymm hs))
    (fun he => hs.ne (hh.2.mp he.symm))

theorem geoMonge (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (hm : StrictMono x)
    (a b c d : Fin 7) (hab : a < b) (hcd : c < d) :
    W (realVars x) a d + W (realVars x) b c < W (realVars x) a c + W (realVars x) b d := by
  simpa only [coordW] using RealModel.W_monge hp hm a b c d hab hcd

theorem geoInc (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (hm : StrictMono x) :
    StrictMono (L (realVars x)) := by
  intro i j hij
  simpa only [coordL] using RealModel.L_mono hp hm hij

theorem signHigh {x : Fin 7 → ℝ} {m : ℕ} (hm : Matches x m)
    (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (bit : m.testBit (quads.idxOf (i,j,k,l)) = true) :
    0 < L (realVars x) i + L (realVars x) j + L (realVars x) k + L (realVars x) l := by
  simpa only [coordL,RealModel.L,bit,if_true] using hm i j k l hij hjk hkl

theorem signLow {x : Fin 7 → ℝ} {m : ℕ} (hm : Matches x m)
    (i j k l : Fin 7) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (bit : m.testBit (quads.idxOf (i,j,k,l)) = false) :
    L (realVars x) i + L (realVars x) j + L (realVars x) k + L (realVars x) l < 0 := by
  simpa only [coordL,RealModel.L,bit,Bool.false_eq_true,if_false] using hm i j k l hij hjk hkl

end E827Hard
