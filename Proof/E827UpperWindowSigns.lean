module

public import Proof.E827UpperWindow
public import Proof.E827UpperInputGeometry

@[expose] public section

/-! Convert a realized sign mask into the geometric inputs for the window
collision theorem. Only products of four distinct indices need strict signs. -/

namespace E827Upper.Window

open E827.SignPatterns

private abbrev Q (n : ℕ) := Fin n × Fin n × Fin n × Fin n

private def sorted {n : ℕ} [NeZero n] (i j k l : Fin n) : Q n :=
  let a := min i j; let b := max i j; let c := min k l; let d := max k l
  let middle₁ := max a c; let middle₂ := min b d
  (min a c,min middle₁ middle₂,max middle₁ middle₂,max b d)

private def Correct {n : ℕ} [NeZero n] (i j k l : Fin n) : Prop :=
  let q := sorted i j k l
  q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
    [q.1,q.2.1,q.2.2.1,q.2.2.2].Perm [i,j,k,l]

private instance {n : ℕ} [NeZero n] (i j k l : Fin n) : Decidable (Correct i j k l) := by
  unfold Correct
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem sorted_seven : ∀ i j k l : Fin 7, [i,j,k,l].Nodup → Correct i j k l := by decide

private theorem sorted_five : ∀ i j k l : Fin 5, [i,j,k,l].Nodup → Correct i j k l := by decide

private theorem prod_perm {α : Type*} (f : α → ℝ) {i j k l a b c d : α}
    (h : [i,j,k,l].Perm [a,b,c,d]) : f i*f j*f k*f l = f a*f b*f c*f d := by
  simpa [mul_assoc] using (h.map f).prod_eq

theorem product_sign_of_matches {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) {i j k l : Fin 7} (hi : i < j) (hj : j < k) (hk : k < l) :
    if m.testBit (quads.idxOf (i,j,k,l)) then 1 < x i*x j*x k*x l else x i*x j*x k*x l < 1 := by
  have he := hm i j k l hi hj hk
  have hp : 0 < x i*x j*x k*x l := mul_pos (mul_pos (mul_pos (pos _) (pos _)) (pos _)) (pos _)
  have log_prod : Real.log (x i*x j*x k*x l) =
      Real.log (x i)+Real.log (x j)+Real.log (x k)+Real.log (x l) := by
    simp [Real.log_mul, (pos _).ne']
  rw [← log_prod] at he
  cases hbit : m.testBit (quads.idxOf (i,j,k,l)) <;> simp [hbit] at he ⊢
  · exact (Real.log_neg_iff hp).mp he
  · exact (Real.log_pos_iff hp.le).mp he

theorem noUnitFour_of_matches {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) : NoUnitFour x := by
  intro i j k l hd
  obtain ⟨hi,hj,hk,perm⟩ := sorted_seven i j k l hd
  rw [← prod_perm x perm]
  have h := product_sign_of_matches pos hm hi hj hk
  split at h
  · exact h.ne'
  · exact h.ne

/-- The four-index subsets of five labels in lexicographic order. -/
def subQuads : List (Fin 5 × Fin 5 × Fin 5 × Fin 5) := [(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)]

private theorem sorted_mem {i j k l : Fin 5} (hi : i<j) (hj : j<k) (hk : k<l) :
    (i,j,k,l) ∈ subQuads :=
  (by decide : ∀ i j k l : Fin 5, i<j → j<k → k<l → (i,j,k,l) ∈ subQuads) i j k l hi hj hk

/-- All five bits of this window equal the supplied Boolean sign. -/
def uniformMask (m : ℕ) (w : Fin 5 → Fin 7) (v : Bool) : Bool :=
  subQuads.all (fun q => m.testBit (quads.idxOf (w q.1,w q.2.1,w q.2.2.1,w q.2.2.2)) == v)

private theorem local_sign {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) (w : Fin 5 → Fin 7) (hw : StrictMono w)
    {v : Bool} (hs : uniformMask m w v = true) {i j k l : Fin 5} (hd : [i,j,k,l].Nodup) :
    if v then 1 < x (w i)*x (w j)*x (w k)*x (w l) else x (w i)*x (w j)*x (w k)*x (w l) < 1 := by
  obtain ⟨hi,hj,hk,perm⟩ := sorted_five i j k l hd
  have hbit := List.all_eq_true.mp hs _ (sorted_mem hi hj hk)
  have h := product_sign_of_matches pos hm (hw hi) (hw hj) (hw hk)
  simp only [beq_iff_eq] at hbit
  rw [hbit] at h
  simpa only [prod_perm (fun z => x (w z)) perm] using h

theorem allHigh_of_mask {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) (w : Fin 5 → Fin 7) (hw : StrictMono w)
    (hs : uniformMask m w true = true) : AllHigh x w :=
  fun _ _ _ _ hd => local_sign pos hm w hw hs hd

theorem allLow_of_mask {x : Fin 7 → ℝ} (pos : ∀ i, 0 < x i) {m : ℕ}
    (hm : E827Hard.Matches x m) (w : Fin 5 → Fin 7) (hw : StrictMono w)
    (hs : uniformMask m w false = true) : AllLow x w :=
  fun _ _ _ _ hd => local_sign pos hm w hw hs hd

end E827Upper.Window
