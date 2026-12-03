module

public import Proof.HardKernelVars
public import Proof.E827UpperInputGeometry
public import Proof.E827UpperReciprocal

@[expose] public section

/-! Symmetric edge coordinates and signed swap comparisons for the hard-case certificates. -/

namespace E827Hard

namespace RealModel

open E827Upper

noncomputable def L (x : Fin 7 → ℝ) (i : Fin 7) := Real.log (x i)

noncomputable def W (x : Fin 7 → ℝ) (i j : Fin 7) :=
  logEdge (x (min i j)) (x (max i j))

theorem W_eq (x : Fin 7 → ℝ) (i j : Fin 7) : W x i j = logEdge (x i) (x j) := by
  rcases le_total i j with h | h
  · simp [W, min_eq_left h, max_eq_right h]
  · simp [W, min_eq_right h, max_eq_left h, logEdge, mul_comm, add_comm]

theorem W_comm (x : Fin 7 → ℝ) (i j : Fin 7) : W x i j = W x j i := by
  simp [W, min_comm, max_comm]

theorem L_mono {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (hm : StrictMono x) :
    StrictMono (L x) := fun i _ hij => Real.log_lt_log (hp i) (hm hij)

theorem W_monge {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (hm : StrictMono x)
    (a b c d : Fin 7) (hab : a < b) (hcd : c < d) :
    W x a d + W x b c < W x a c + W x b d := by
  simpa only [W_eq] using logEdge_monge (hp a) (hp b) (hp c) (hp d) (hm hab) (hm hcd)

noncomputable def G (x : Fin 7 → ℝ) (a b c : Fin 7) :=
  W x a b + W x a c + W x b c

theorem G_log (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (a b c : Fin 7) :
    G x a b c = Real.log (squaredScore (x a) (x b) (x c)) := by
  simp only [G, W_eq, log_score _ _ _ (hp a) (hp b) (hp c)]

theorem shared_edge (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i) (hm : StrictMono x)
    (a b u v : Fin 7) (huv : u < v) :
    (G x a b u < G x a b v ↔ 0 < L x u + L x v + L x a + L x b) ∧
    (G x a b u = G x a b v ↔ L x u + L x v + L x a + L x b = 0) := by
  let p := x a * x b * x u * x v
  have hpos : 0 < p := mul_pos (mul_pos (mul_pos (hp a) (hp b)) (hp u)) (hp v)
  have vp : 0 < x v - x u := sub_pos.mpr (hm huv)
  have coef : 0 < (1+x a*x b)*(x v-x u) := mul_pos (by have := mul_pos (hp a) (hp b); linarith) vp
  have hh := swap_identity (hp a) (hp b) (hp u) (hp v)
  have logp : L x u + L x v + L x a + L x b = Real.log p := by
    simp only [L, p, Real.log_mul (mul_ne_zero (mul_ne_zero (hp a).ne' (hp b).ne') (hp u).ne') (hp v).ne',
      Real.log_mul (mul_ne_zero (hp a).ne' (hp b).ne') (hp u).ne',
      Real.log_mul (hp a).ne' (hp b).ne']
    ring
  have sp (i : Fin 7) : 0 < squaredScore (x a) (x b) (x i) := by
    unfold squaredScore
    have := hp a
    have := hp b
    have := hp i
    positivity
  rw [G_log x hp, G_log x hp, Real.log_lt_log_iff (sp _) (sp _),
    Real.log_injOn_pos.eq_iff (sp _) (sp _), logp, Real.log_pos_iff hpos.le]
  constructor
  · rw [← sub_pos, hh]
    change 0 < _ * (p-1) / p ↔ _
    rw [<- mul_lt_mul_iff_left₀ hpos, zero_mul, div_mul_cancel₀ _ hpos.ne']
    simpa using (mul_lt_mul_iff_right₀ (b := 0) (c := p-1) coef)
  · constructor
    · intro he
      rw [he, sub_self] at hh
      have hzero : (1+x a*x b)*(x v-x u)*(p-1) = 0 :=
        (div_eq_zero_iff.mp hh.symm).resolve_right hpos.ne'
      have h1 := (mul_eq_zero.mp hzero).resolve_left coef.ne'
      rw [show p=1 by linarith, Real.log_one]
    · intro he
      have h1 := Real.eq_one_of_pos_of_log_eq_zero hpos he
      change _ = _ * (p-1) / p at hh
      rw [h1, sub_self, mul_zero, zero_div] at hh
      exact (sub_eq_zero.mp hh).symm

end RealModel

/-- 28 unordered edges followed by the seven logarithms, in certificate order. -/
noncomputable def realVars (x : Fin 7 → ℝ) : Fin 35 → ℝ :=
  ![RealModel.W x 0 0, RealModel.W x 0 1, RealModel.W x 0 2, RealModel.W x 0 3, RealModel.W x 0 4,
    RealModel.W x 0 5, RealModel.W x 0 6, RealModel.W x 1 1, RealModel.W x 1 2, RealModel.W x 1 3,
    RealModel.W x 1 4, RealModel.W x 1 5, RealModel.W x 1 6, RealModel.W x 2 2, RealModel.W x 2 3,
    RealModel.W x 2 4, RealModel.W x 2 5, RealModel.W x 2 6, RealModel.W x 3 3, RealModel.W x 3 4,
    RealModel.W x 3 5, RealModel.W x 3 6, RealModel.W x 4 4, RealModel.W x 4 5, RealModel.W x 4 6,
    RealModel.W x 5 5, RealModel.W x 5 6, RealModel.W x 6 6, RealModel.L x 0, RealModel.L x 1,
    RealModel.L x 2, RealModel.L x 3, RealModel.L x 4, RealModel.L x 5, RealModel.L x 6]

theorem coordW (x : Fin 7 → ℝ) (i j : Fin 7) :
    W (realVars x) i j = RealModel.W x i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem coordL (x : Fin 7 → ℝ) (i : Fin 7) :
    L (realVars x) i = RealModel.L x i := by
  fin_cases i <;> rfl

theorem coordS (x : Fin 7 → ℝ) (i j k : Fin 7) :
    S (realVars x) i j k = RealModel.G x i j k := by
  simp only [S,coordW,RealModel.G]

end E827Hard
