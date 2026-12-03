module

public import Proof.Erdos827PlaneGeometry

@[expose] public section

/-! Convert an injective list of ten triangle scores into the corresponding
geometric rainbow property in the original Erdős 827 definitions. -/

open EuclideanGeometry Erdos827 Finset

namespace E827

/-- A planar triple cannot lie on circles of two different radii.
This fixed-chord argument is from Chinhai's merged Left to Solve proof,
commit 835e95d3d1268f8636f1bb1901e6e97f665ea0db. -/
theorem onCircleOfRadius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  classical
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, b, hab, hE⟩ := card_eq_two.mp (show (T.erase x).card = 2 by
    have := card_erase_add_one hx; omega)
  have hT' : insert x {a, b} = T := by rw [← hE, insert_erase hx]
  obtain ⟨c, hc⟩ := hT' ▸ hr
  obtain ⟨d, hd⟩ := hT' ▸ hs
  by_cases hcd : c = d
  · exact (hc x (by simp)).symm.trans (hcd ▸ hd x (by simp))
  · have := eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hcd hab
      (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
      (hd a (by simp)) (hd b (by simp)) (hd x (by simp))
    exact False.elim ((notMem_erase x T) (by rw [hE]; rcases this with h | h <;> simp [h]))

/-- Sorted triples of five indices, in lexicographic order. -/
def fiveScoreTriples : List (Fin 5 × Fin 5 × Fin 5) :=
  [(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4),
   (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

/-- All triangle scores in terms of the five squared parameters. -/
noncomputable def fiveScores (x : Fin 5 → ℝ) : List ℝ :=
  fiveScoreTriples.map fun q => score (x q.1) (x q.2.1) (x q.2.2)

private def indexSet (q : Fin 5 × Fin 5 × Fin 5) : Finset (Fin 5) := {q.1,q.2.1,q.2.2}

private theorem triples_cover : (univ : Finset (Fin 5)).powersetCard 3 =
    (fiveScoreTriples.map indexSet).toFinset := by decide

/-- Pairwise distinct scores of the ten triples imply pairwise distinct
circumradii of the five Euclidean points. -/
theorem hasDistinctCircumradii_of_fiveScores (u : Fin 5 → ℝ) (hu : ∀ i, u i ≠ 0)
    (hinj : Function.Injective u) (h : (fiveScores (fun i => (u i)^2)).Nodup) :
    HasDistinctCircumradii (univ.image (fun i => point (u i))) := by
  classical
  let p : Fin 5 → ℝ² := fun i => point (u i)
  let value (q : Fin 5 × Fin 5 × Fin 5) := score ((u q.1)^2) ((u q.2.1)^2) ((u q.2.2)^2)
  have hp : Function.Injective p := point_injective.comp hinj
  have scores_same := (List.nodup_map_iff_inj_on (f := value)
    (show fiveScoreTriples.Nodup by decide)).mp h
  have cover (T : Finset ℝ²) (hT : T ⊆ univ.image p) (hc : T.card = 3) :
      ∃ q ∈ fiveScoreTriples, (indexSet q).image p = T := by
    obtain ⟨I,rfl⟩ := subset_univ_image_iff.mp hT
    have hm : I ∈ (univ : Finset (Fin 5)).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ _, (card_image_of_injective I hp).symm.trans hc⟩
    rw [triples_cover] at hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    exact ⟨q,hq,rfl⟩
  have circle (q : Fin 5 × Fin 5 × Fin 5) :
      OnCircleOfRadius ((indexSet q).image p) (Real.sqrt (value q) / 2) := by
    simpa [indexSet, p, value] using onCircleOfRadius_point (hu q.1) (hu q.2.1) (hu q.2.2)
  have nonneg (q : Fin 5 × Fin 5 × Fin 5) : 0 ≤ value q := by
    dsimp [value, score]
    positivity
  intro T hT U hU h3 h3' hne r hr hs
  obtain ⟨i,hi,rfl⟩ := cover T hT h3
  obtain ⟨j,hj,rfl⟩ := cover U hU h3'
  have hri := onCircleOfRadius_unique h3 hr (circle i)
  have hrj := onCircleOfRadius_unique h3' hs (circle j)
  have hsqrt : Real.sqrt (value i) = Real.sqrt (value j) := by linarith
  have he := (Real.sqrt_inj (nonneg i) (nonneg j)).mp hsqrt
  exact hne (congrArg (fun q => (indexSet q).image p) (scores_same i hi j hj he))

end E827
