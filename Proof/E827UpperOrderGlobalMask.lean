module

public import Proof.E827UpperInputGeometry

@[expose] public section

/-! The signs of the 35 actual logarithmic four-sums can be packed into a
natural number, independently of their section of the finite order search. -/
namespace E827Upper.Ordinary
open E827.SignPatterns

private def markBits : List Nat → Nat
  | [] => 0
  | i :: is => 2^i ||| markBits is

private theorem bit_markBits (xs : List Nat) (i : Nat) :
    (markBits xs).testBit i = decide (i ∈ xs) := by
  induction xs with
  | nil => simp [markBits]
  | cons a as ih => simp [markBits,Nat.testBit_two_pow,ih,eq_comm]

theorem sorted_quad_mem : ∀ i j k l : Fin 7, i < j → j < k → k < l → (i,j,k,l) ∈ quads := by decide

theorem index_lt_35 {q : Quad} (h : q ∈ quads) : quads.idxOf q < 35 := by
  rw [← quads_count]
  exact List.idxOf_lt_length_iff.mpr h

/-- The chosen mask uses exactly the positive four-log sums of the data. -/
theorem exists_matches (x : Fin 7 → ℝ)
    (gp : ∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0) :
    ∃ m, E827Hard.Matches x m := by
  classical
  let s (q : Quad) := total (fun i => Real.log (x i)) q
  let indices := (List.range 35).filter (fun i => decide (0 < s quads[i]!))
  refine ⟨markBits indices, ?_⟩
  intro i j k l hij hjk hkl
  let q : Quad := (i,j,k,l)
  have hq : q ∈ quads := sorted_quad_mem _ _ _ _ hij hjk hkl
  have hl := index_lt_35 hq
  have hg : quads[quads.idxOf q]! = q := by
    rw [getElem!_pos quads (quads.idxOf q) (List.idxOf_lt_length_iff.mpr hq)]
    exact List.getElem_idxOf _
  have hb : (markBits indices).testBit (quads.idxOf q) = decide (0 < s q) := by
    rw [bit_markBits]
    apply Bool.eq_iff_iff.mpr
    simp only [indices, decide_eq_true_eq, List.mem_filter, List.mem_range, hl, true_and, hg]
    norm_num
  change if (markBits indices).testBit (quads.idxOf q) then 0 < s q else s q < 0
  rw [hb]
  split
  · next h => simpa using h
  · next h =>
      have hz : s q ≠ 0 := gp _ _ _ _ hij hjk hkl
      have h' : ¬ 0 < s q := by simpa using h
      exact lt_of_le_of_ne (le_of_not_gt h') hz

theorem matches_of_agree {x : Fin 7 → ℝ} {m n : Nat} (hm : E827Hard.Matches x m)
    (hb : ∀ i : Fin 35, m.testBit i.val = n.testBit i.val) : E827Hard.Matches x n := by
  intro i j k l hij hjk hkl
  have h := hb ⟨quads.idxOf (i,j,k,l), index_lt_35 (sorted_quad_mem _ _ _ _ hij hjk hkl)⟩
  change m.testBit _ = n.testBit _ at h
  rw [← h]
  exact hm _ _ _ _ hij hjk hkl

end E827Upper.Ordinary
