module

public import Proof.Erdos827UpperReduction

@[expose] public section

/-! Transfer the rectangular-hyperbola upper bound through a Euclidean similarity. -/

open EuclideanGeometry
open scoped EuclideanGeometry
namespace E827

private theorem circle_pullback (f : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℝ} (hk : 0 < k)
    (hd : ∀ a b : ℝ², dist (f a) (f b) = k * dist a b)
    {U : Finset ℝ²} {r : ℝ} (h : Erdos827.OnCircleOfRadius U r) :
    Erdos827.OnCircleOfRadius (U.map f.symm.toEquiv.toEmbedding) (r/k) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨f.symm c, ?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  apply (eq_div_iff hk.ne').mpr
  have hh := hd (f.symm q) (f.symm c)
  rw [f.apply_symm_apply, f.apply_symm_apply,hc q hq] at hh
  change dist (f.symm q) (f.symm c) * k = r
  rw [mul_comm]
  exact hh.symm

private theorem gp_pullback (f : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℝ}
    (hd : ∀ a b : ℝ², dist (f a) (f b) = k * dist a b)
    {S : Finset ℝ²} (hg : InGeneralPosition (S : Set ℝ²)) :
    InGeneralPosition (↑(S.map f.symm.toEquiv.toEmbedding) : Set ℝ²) := by
  let A := S.map f.symm.toEquiv.toEmbedding
  have ff {a : ℝ²} (ha : a ∈ A) : f a ∈ S := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp ha
    simpa using hp
  constructor
  · intro a ha b hb c hc hab hbc hac
    have h := hg.1 (ff ha) (ff hb) (ff hc) (f.injective.ne hab) (f.injective.ne hbc) (f.injective.ne hac)
    have hi := affineIndependent_iff_not_collinear_set.mpr h
    apply affineIndependent_iff_not_collinear_set.mp
    apply f.affineIndependent_iff.mp
    have funcs : (f ∘ ![a,b,c]) = ![f a,f b,f c] := by
      funext i
      fin_cases i <;> rfl
    rw [funcs]
    exact hi
  · intro T hT h4 hcos
    have hs : f '' T ⊆ (S : Set ℝ²) := by
      rintro _ ⟨p,hp,rfl⟩
      exact ff (hT hp)
    apply hg.2 (f '' T) hs (by rwa [Set.ncard_image_of_injective _ f.injective])
    obtain ⟨c,r,h⟩ := hcos
    refine ⟨f c,k*r,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw [hd,h p hp]

/-- Includes translations, rotations, reflections and changes of scale of the
standard rectangular hyperbola. The affine isomorphism is required to multiply
all distances by the same positive constant. -/
theorem good_five_on_similar_hyperbola_of_seven (hs : SevenScoreSelection)
    (f : ℝ² ≃ᵃ[ℝ] ℝ²) {k : ℝ} (hk : 0 < k)
    (hd : ∀ a b : ℝ², dist (f a) (f b) = k * dist a b)
    {S : Finset ℝ²} (hn : 13 ≤ S.card) (hg : InGeneralPosition (S : Set ℝ²))
    (hc : ∀ p ∈ S, (f.symm p) 0 * (f.symm p) 1 = 1) :
    ∃ T ⊆ S, T.card = 5 ∧ Erdos827.HasDistinctCircumradii T := by
  classical
  let A := S.map f.symm.toEquiv.toEmbedding
  have curve : ∀ p ∈ A, p 0 * p 1 = 1 := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    exact hc q hq
  obtain ⟨T,hT,h5,hgood⟩ := good_five_on_hyperbola_of_seven hs (by simpa [A] using hn : 13 ≤ A.card)
    (gp_pullback f hd hg) curve
  let V := T.map f.toEquiv.toEmbedding
  have back {U : Finset ℝ²} (hh : U ⊆ V) : U.map f.symm.toEquiv.toEmbedding ⊆ T := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp (hh hq)
    simpa using hp
  refine ⟨V,?_,by simpa [V] using h5,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (hT hq)
    simpa using hv
  · intro U hU U' hU' h3 h3' hne r hu hv
    exact hgood _ (back hU) _ (back hU') (by simpa using h3) (by simpa using h3')
      (fun e => hne (Finset.map_injective _ e)) _ (circle_pullback f hk hd hu) (circle_pullback f hk hd hv)

end E827
