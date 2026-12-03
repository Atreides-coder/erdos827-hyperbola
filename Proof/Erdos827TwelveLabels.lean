module

public import Proof.Erdos827Defs

@[expose] public section

namespace E827

abbrev Label := Fin 6 × Bool

def lower : Fin 6 → ℕ := ![500,625,4000,14944,32000,81656]
def upper : Fin 6 → ℕ := ![500,640,4000,15752,32000,83096]

def Box (x : Fin 6 → ℝ) := ∀ i, (lower i : ℝ) ≤ 8000 * x i ∧ 8000 * x i ≤ upper i

theorem box_pos {x : Fin 6 → ℝ} (h : Box x) (i) : 0 < x i := by
  have hp : ∀ j, 0 < lower j := by decide
  have hr : (0:ℝ) < lower i := by exact_mod_cast hp i
  linarith [(h i).1]

theorem box_inj {x : Fin 6 → ℝ} (h : Box x) : Function.Injective x := by
  have sep : ∀ i j : Fin 6, i < j → upper i < lower j := by decide
  have mono : StrictMono x := by
    intro i j hij
    have hr : (upper i : ℝ) < lower j := by exact_mod_cast sep i j hij
    linarith [(h i).2, (h j).1]
  exact mono.injective

noncomputable def parameter (x : Fin 6 → ℝ) (i : Label) : ℝ :=
  if i.2 then Real.sqrt (x i.1) else -Real.sqrt (x i.1)

theorem parameter_sq {x : Fin 6 → ℝ} (h : Box x) (i : Label) :
    parameter x i ^ 2 = x i.1 := by
  rcases i with ⟨i,s⟩
  cases s <;> simp [parameter, Real.sq_sqrt (box_pos h i).le]

theorem parameter_ne_zero {x : Fin 6 → ℝ} (h : Box x) (i) : parameter x i ≠ 0 := by
  intro hz
  have := parameter_sq h i
  rw [hz] at this
  linarith [box_pos h i.1]

theorem parameter_inj {x : Fin 6 → ℝ} (h : Box x) : Function.Injective (parameter x) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ he
  have hsq := congrArg (fun z : ℝ => z^2) he
  change parameter x (i,s)^2 = parameter x (j,t)^2 at hsq
  simp only [parameter_sq h] at hsq
  obtain rfl : i = j := box_inj h hsq
  have hp := Real.sqrt_pos.2 (box_pos h i)
  cases s <;> cases t <;> simp [parameter] at he ⊢ <;> linarith

private theorem three_signs (i j k : Label) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ (i.1 = j.1 ∧ j.1 = k.1) := by
  rcases i with ⟨i,a⟩; rcases j with ⟨j,b⟩; rcases k with ⟨k,c⟩
  rintro ⟨rfl,rfl⟩
  cases a <;> cases b <;> cases c <;> simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem product_gap : ∀ i j k l : Fin 6,
    ¬(i=j ∧ j=k) → ¬(i=j ∧ j=l) → ¬(i=k ∧ k=l) → ¬(j=k ∧ k=l) →
    upper i * upper j * upper k * upper l < 8000^4 ∨
    8000^4 < lower i * lower j * lower k * lower l := by decide

theorem four_product_ne {x : Fin 6 → ℝ} (h : Box x) (i j k l : Label)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    parameter x i * parameter x j * parameter x k * parameter x l ≠ 1 := by
  intro he
  have hs := congrArg (fun z : ℝ => z^2) he
  change (_)^2 = (1:ℝ)^2 at hs
  simp only [mul_pow,parameter_sq h,one_pow] at hs
  have hh : (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) = (8000:ℝ)^4 := by
    linear_combination 8000^4 * hs
  have hp (t : Label) : 0 ≤ 8000 * x t.1 := by have := box_pos h t.1; positivity
  have hi := hp i
  have hj := hp j
  have hk := hp k
  have hL := hp l
  rcases product_gap i.1 j.1 k.1 l.1 (three_signs i j k hij hik hjk)
    (three_signs i j l hij hil hjl) (three_signs i k l hik hil hkl)
    (three_signs j k l hjk hjl hkl) with hu | hl
  · have hu' : (upper i.1:ℝ) * upper j.1 * upper k.1 * upper l.1 < (8000:ℝ)^4 := by exact_mod_cast hu
    apply (not_lt_of_ge (hh ▸ (show (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) ≤
        (upper i.1:ℝ)*upper j.1*upper k.1*upper l.1 by
          gcongr <;> exact (h _).2))) hu'
  · have hl' : (8000:ℝ)^4 < (lower i.1:ℝ)*lower j.1*lower k.1*lower l.1 := by exact_mod_cast hl
    apply (not_lt_of_ge (hh ▸ (show (lower i.1:ℝ)*lower j.1*lower k.1*lower l.1 ≤
        (8000*x i.1)*(8000*x j.1)*(8000*x k.1)*(8000*x l.1) by
          gcongr <;> exact (h _).1))) hl'

end E827
