module

public import Proof.Erdos827ScoreBridge
public import Proof.E827UpperSignPatterns

@[expose] public section

/-! Coordinate interchange on xy=1 sends sorted squared parameters to the
reciprocals in reverse order and pairs the difficult sign patterns. -/

namespace E827

theorem score_inv {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    score a⁻¹ b⁻¹ c⁻¹ = score a b c := by
  unfold score
  field_simp
  ring

theorem score_reverse (a b c : ℝ) : score c b a = score a b c := by unfold score; ring

private def reverseTriple (q : Fin 5 × Fin 5 × Fin 5) :=
  (q.2.2.rev, q.2.1.rev, q.1.rev)

private theorem reverseTriples_perm :
    (fiveScoreTriples.map reverseTriple).Perm fiveScoreTriples := by decide

theorem inverse_reverse_five (x : Fin 5 → ℝ) (hp : ∀ i, x i ≠ 0) :
    (fiveScores (fun i => (x i.rev)⁻¹)).Nodup ↔ (fiveScores x).Nodup := by
  let f (q : Fin 5 × Fin 5 × Fin 5) := score (x q.1) (x q.2.1) (x q.2.2)
  have heq : fiveScores (fun i => (x i.rev)⁻¹) =
      (fiveScoreTriples.map reverseTriple).map f := by
    unfold fiveScores
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    simp only [f,Function.comp_apply,reverseTriple,score_inv (hp _) (hp _) (hp _)]
    exact (score_reverse _ _ _).symm
  rw [heq]
  exact (reverseTriples_perm.map f).nodup_iff

noncomputable def reciprocal (x : Fin 7 → ℝ) (i : Fin 7) := (x i.rev)⁻¹

theorem reciprocal_mono {x : Fin 7 → ℝ} (hp : ∀ i, 0 < x i) (hm : StrictMono x) :
    StrictMono (reciprocal x) := by
  intro i j hij
  exact inv_lt_inv₀ (hp _) (hp _) |>.mpr (hm (Fin.rev_lt_rev.mpr hij))

/-- A five-point witness in the reciprocal chamber gives one in the original chamber. -/
theorem transfer_reciprocal_selection (x : Fin 7 → ℝ) (hp : ∀ i, 0 < x i)
    (h : ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => reciprocal x (e i))).Nodup) :
    ∃ e : Fin 5 ↪o Fin 7, (fiveScores (fun i => x (e i))).Nodup := by
  obtain ⟨e,he⟩ := h
  let v (i : Fin 5) := (e i.rev).rev
  have hv : StrictMono v := by
    intro i j hij
    exact Fin.rev_lt_rev.mpr (e.strictMono (Fin.rev_lt_rev.mpr hij))
  refine ⟨OrderEmbedding.ofStrictMono v hv,?_⟩
  apply (inverse_reverse_five (fun i => x (v i)) (fun i => (hp _).ne')).mp
  simpa [v,reciprocal] using he

namespace SignPatterns

def reflectQuad (q : Quad) : Quad := (q.2.2.2.rev,q.2.2.1.rev,q.2.1.rev,q.1.rev)

theorem positive_reciprocal_iff (x : Fin 7 → ℝ) (q : Quad)
    (hz : total (fun i => Real.log (x i)) (reflectQuad q) ≠ 0) :
    0 < total (fun i => Real.log (reciprocal x i)) q ↔
      ¬0 < total (fun i => Real.log (x i)) (reflectQuad q) := by
  unfold total reflectQuad at *
  simp only [reciprocal, Real.log_inv]
  constructor
  · intro h hpos
    linarith
  · intro h
    have hn := lt_of_le_of_ne (le_of_not_gt h) hz
    linarith

/-- Lexicographic bit encoding used by the finite certificates. -/
def reflectMask (m : ℕ) : ℕ := (quads.mapIdx (fun i q =>
  if m.testBit (quads.idxOf (reflectQuad q)) then 0 else 2^i)).sum

theorem hard_mask_pairs :
    [(34293612544,34352391040),(34327166976,34352390912),(34327199744,34352390656),
     (34343976960,34352382464),(34327200256,34352390144)].all
       (fun p : ℕ × ℕ => reflectMask p.1 == p.2 && reflectMask p.2 == p.1) = true := by decide

end SignPatterns

end E827
