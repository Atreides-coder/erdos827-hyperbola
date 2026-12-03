module

public import Proof.E827UpperOrderGlobal
public import Proof.E827UpperOrderGlobalGeometry
public import Proof.E827UpperOrderGlobalMask

@[expose] public section

/-! Every ordered real configuration with no good five lies in one of the
ten explicitly listed exceptional four-log sign chambers. -/
namespace E827Upper.Ordinary

theorem hard_of_no_selection (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : ∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0)
    (bad : ¬ ∃ e : Fin 5 ↪o Fin 7, (E827.fiveScores (fun i => x (e i))).Nodup) :
    ∃ m ∈ hardMasks, E827Hard.Matches x m := by
  obtain ⟨m,hm⟩ := exists_matches x gp
  obtain ⟨p,s,hw,hp⟩ := exists_world_of_no_selection x pos ord m hm bad
  obtain ⟨k,hk,hb⟩ := hard_of_world hw
  exact ⟨k,hk,matches_of_agree hm (fun i => (hp i).symm.trans (hb i))⟩

/-- The original five-score selection conclusion on every ordinary chamber. -/
theorem selection_of_ordinary (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (gp : ∀ i j k l, i < j → j < k → k < l →
      Real.log (x i) + Real.log (x j) + Real.log (x k) + Real.log (x l) ≠ 0)
    (h : ∀ m ∈ hardMasks, ¬ E827Hard.Matches x m) :
    ∃ e : Fin 5 ↪o Fin 7, (E827.fiveScores (fun i => x (e i))).Nodup := by
  by_contra bad
  obtain ⟨m,hm,hmatches⟩ := hard_of_no_selection x pos ord gp bad
  exact h m hm hmatches

end E827Upper.Ordinary
