module

public import Proof.E827UpperCollisionIdentity
public import Proof.E827UpperAnalytic
public import Proof.E827UpperLinearBranches

@[expose] public section

/-! Semantic lemmas for the real edge weights in the seven-point order model.
The real identities also apply to repeated indices in the auxiliary triples. -/

namespace E827Upper

noncomputable def realWeights (x : Fin 7 → ℝ) (i j : Fin 7) : ℝ := logEdge (x i) (x j)

private theorem score_eq (u v w : ℝ) : squaredScore u v w = E827.score u v w := by
  unfold squaredScore E827.score
  ring

private theorem posScore {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    0 < E827.score u v w := by unfold E827.score; positivity

theorem real_edgeScore (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (i j k : Fin 7) :
    edgeScore (realWeights x) i j k = Real.log (E827.score (x i) (x j) (x k)) := by
  rw [← score_eq, log_score _ _ _ (pos i) (pos j) (pos k)]
  rfl

theorem real_edgeScore_lt_iff (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (i j k u v w : Fin 7) :
    edgeScore (realWeights x) i j k < edgeScore (realWeights x) u v w ↔
      E827.score (x i) (x j) (x k) < E827.score (x u) (x v) (x w) := by
  rw [real_edgeScore x pos, real_edgeScore x pos]
  exact Real.log_lt_log_iff (posScore (pos i) (pos j) (pos k)) (posScore (pos u) (pos v) (pos w))

theorem real_edgeScore_eq_iff (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (i j k u v w : Fin 7) :
    edgeScore (realWeights x) i j k = edgeScore (realWeights x) u v w ↔
      E827.score (x i) (x j) (x k) = E827.score (x u) (x v) (x w) := by
  rw [real_edgeScore x pos, real_edgeScore x pos]
  exact Real.log_injOn_pos.eq_iff (posScore (pos i) (pos j) (pos k))
    (posScore (pos u) (pos v) (pos w))

/-- At a collision at u, the ordering at another apex v is determined by the
order of the two pair-products and the relative position of the two apexes. -/
theorem moving_apex_lt_iff {u v a z b c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 < a) (hz : 0 < z) (hb : 0 < b) (hc : 0 < c)
    (he : E827.score u a z = E827.score u b c) :
    E827.score v a z < E827.score v b c ↔ (a*z-b*c)*(v-u) < 0 := by
  have eq := E827.moving_apex_difference u v a z b c hu.ne' hv.ne' ha.ne' hz.ne' hb.ne' hc.ne'
  rw [he, sub_self, sub_zero] at eq
  have hD : 0 < a*z*b*c*u*v := by positivity
  have hN : 0 < 1+a*z*b*c*u*v := by positivity
  calc
    _ ↔ (E827.score v a z - E827.score v b c)*(a*z*b*c*u*v) < 0 := by
      simpa [sub_neg] using (mul_lt_mul_iff_left₀ (b := E827.score v a z - E827.score v b c)
        (c := 0) hD).symm
    _ ↔ _ := by rw [eq]; simpa using (mul_lt_mul_iff_left₀ (b := (a*z-b*c)*(v-u)) (c := 0) hN)

/-- If the distinguished leg a is an extreme of the four legs, this reads
the strict sign of the pair-product from the opposite four-point product. -/
theorem extreme_leg_iff {t a z b c : ℝ} (ht : 0 < t) (ha : 0 < a) (hz : 0 < z)
    (hb : 0 < b) (hc : 0 < c) (extreme : 0 < (b-a)*(c-a))
    (he : E827.score t a z = E827.score t b c) :
    (a*z < b*c ↔ 1 < t*b*c*z) ∧ (b*c < a*z ↔ t*b*c*z < 1) := by
  have hab : a ≠ b := by rintro rfl; simp at extreme
  have hac : a ≠ c := by rintro rfl; simp at extreme
  have both := E827.collision_leg_sign ht ha hz hb hc hab hac he
  have opp : (a*z-b*c)*(t*b*c*z-1) < 0 := neg_of_mul_neg_left both extreme.le
  rcases mul_neg_iff.mp opp with ⟨hp, ht⟩ | ⟨hp, ht⟩ <;>
    constructor <;> constructor <;> intro h <;> linarith only [hp, ht, h]

/-- A genuine one-apex collision always has strictly ordered pair-products. -/
theorem collision_pair_product_ne {t a z b c : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hz : 0 < z) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c)
    (he : E827.score t a z = E827.score t b c) : a*z ≠ b*c := by
  intro hp
  have bad := E827.collision_leg_sign ht ha hz hb hc hab hac he
  simp [hp] at bad

/-- In a uniform-sign window the least and greatest legs of a collision
cannot lie in different pairs. Only the two signs complementary to those
extremes are required. -/
theorem no_collision_of_separated_extremes {t a z b c : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hz : 0 < z) (hb : 0 < b) (hc : 0 < c)
    (hab : a < b) (hac : a < c) (hzc : z < c)
    (uniform : (1 < t*b*c*z ∧ 1 < t*a*z*b) ∨ (t*b*c*z < 1 ∧ t*a*z*b < 1)) :
    E827.score t a z ≠ E827.score t b c := by
  intro eq
  have rev : E827.score t c b = E827.score t a z := by
    rw [eq]
    simp only [E827.score, mul_comm, mul_left_comm]
  have low := extreme_leg_iff ht ha hz hb hc
    (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)) eq
  have high := extreme_leg_iff ht hc hb ha hz
    (mul_pos_of_neg_of_neg (sub_neg.mpr hac) (sub_neg.mpr hzc)) rev
  rw [mul_comm c b] at high
  rcases uniform with ⟨u, v⟩ | ⟨u, v⟩
  · exact (low.1.mpr u).not_gt (high.1.mpr v)
  · exact (low.2.mpr u).not_gt (high.2.mpr v)

end E827Upper
