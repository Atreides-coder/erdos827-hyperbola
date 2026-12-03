module

public import Proof.E827UpperHardReal

@[expose] public section

/-! Reflection pairs the ten residual chambers. Strict sign data transfer in both directions. -/

namespace E827Hard

open E827 E827.SignPatterns

def Mirrored (m n : ℕ) : Prop :=
  ∀ i j k l : Fin 7, i < j → j < k → k < l →
    n.testBit (quads.idxOf (i,j,k,l)) =
      !(m.testBit (quads.idxOf (l.rev,k.rev,j.rev,i.rev)))

theorem matches_reciprocal {m n : ℕ} {x : Fin 7 → ℝ} (h : Matches x m) (hr : Mirrored m n) :
    Matches (reciprocal x) n := by
  intro i j k l hij hjk hkl
  rw [hr i j k l hij hjk hkl]
  have prev := h l.rev k.rev j.rev i.rev (Fin.rev_lt_rev.mpr hkl) (Fin.rev_lt_rev.mpr hjk)
    (Fin.rev_lt_rev.mpr hij)
  cases he : m.testBit (quads.idxOf (l.rev,k.rev,j.rev,i.rev)) <;>
    simp only [he, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      reciprocal, Real.log_inv] at prev ⊢ <;> linarith

def Nonzero (x : Fin 7 → ℝ) : Prop :=
  ∀ i j k l : Fin 7, i < j → j < k → k < l →
    Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0

theorem Matches.nonzero {x : Fin 7 → ℝ} {m : ℕ} (h : Matches x m) : Nonzero x := by
  intro i j k l hij hjk hkl
  have ht := h i j k l hij hjk hkl
  split at ht
  · exact ht.ne'
  · exact ht.ne

def Good (x : Fin 7 → ℝ) : Prop :=
  ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => x (e i))).Nodup

def ChamberGood (m : ℕ) : Prop :=
  ∀ x : Fin 7 → ℝ, (∀ i, 0 < x i) → StrictMono x → Matches x m → Good x

theorem good_of_mirrored {m n : ℕ} (hr : Mirrored m n) (hn : ChamberGood n) : ChamberGood m := by
  intro x hp hm h
  apply transfer_reciprocal_selection _ hp
  exact hn (reciprocal x) (fun i => inv_pos.mpr (hp _)) (reciprocal_mono hp hm)
    (matches_reciprocal h hr)

set_option maxHeartbeats 3000000 in
theorem hard_mirrors :
    Mirrored 34352391040 34293612544 ∧ Mirrored 34352390912 34327166976 ∧
    Mirrored 34352390656 34327199744 ∧ Mirrored 34352382464 34343976960 ∧
    Mirrored 34352390144 34327200256 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold Mirrored <;> decide

end E827Hard
