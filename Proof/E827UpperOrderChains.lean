module

public import Proof.E827UpperAnalytic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Perm.Basic

@[expose] public section

/-! Explicit rainbow five-sets on 16 open regions of ordered squared magnitudes.
The hypotheses only use the four-product signs needed by each proof. Together
the regions include 100 of the 352 order ideals of signs for seven magnitudes. -/
namespace E827Upper

abbrev IndexTriple := Fin 7 × Fin 7 × Fin 7

def fiveTriples (a b c d e : Fin 7) : List IndexTriple :=
  [(a,b,c), (a,b,d), (a,b,e), (a,c,d), (a,c,e), (a,d,e),
   (b,c,d), (b,c,e), (b,d,e), (c,d,e)]

noncomputable def tripleValue (x : Fin 7 → ℝ) (t : IndexTriple) : ℝ :=
  squaredScore (x t.1) (x t.2.1) (x t.2.2)

/-- An ascending chain for five indices 1 2 3 4 5. -/
theorem chamber_chain_00 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : x 1 * x 2 * x 3 * x 6 < 1)
    (h1245 : x 1 * x 2 * x 4 * x 5 < 1)
    (h1256 : x 1 * x 2 * x 5 * x 6 < 1)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h1346 : 1 < x 1 * x 3 * x 4 * x 6)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 1 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 1 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 1 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : x 1 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_lt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 2 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (1, 4, 5), (1, 3, 5), (1, 3, 4), (1, 2, 5), (1, 2, 4), (1, 2, 3)]
  have perm : (fiveTriples 1 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_01 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h1236 : x 1 * x 2 * x 3 * x 6 < 1)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h1346 : x 1 * x 3 * x 4 * x 6 < 1)
    (h2345 : x 2 * x 3 * x 4 * x 5 < 1)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : x 2 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : x 2 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 1 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 1) (pos 4) (ord (show (1 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : x 1 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_lt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 1 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 1) (pos 5) (ord (show (1 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 2 3 4 5. -/
theorem chamber_chain_02 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0245 : x 0 * x 2 * x 4 * x 5 < 1)
    (h0256 : x 0 * x 2 * x 5 * x 6 < 1)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h0346 : 1 < x 0 * x 3 * x 4 * x 6)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 0 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 0 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : 1 < x 0 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_gt (pos 0) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 2 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (0, 4, 5), (0, 3, 5), (0, 3, 4), (0, 2, 5), (0, 2, 4), (0, 2, 3)]
  have perm : (fiveTriples 0 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 3 4 5. -/
theorem chamber_chain_03 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0136 : x 0 * x 1 * x 3 * x 6 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h0346 : 1 < x 0 * x 3 * x 4 * x 6)
    (h1345 : 1 < x 1 * x 3 * x 4 * x 5)
    : ((fiveTriples 0 1 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 0 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : 1 < x 0 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_gt (pos 0) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0136
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 3, 4), (1, 3, 5), (1, 4, 5), (3, 4, 5), (0, 4, 5), (0, 3, 5), (0, 3, 4), (0, 1, 5), (0, 1, 4), (0, 1, 3)]
  have perm : (fiveTriples 0 1 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_04 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0256 : 1 < x 0 * x 2 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h2345 : x 2 * x 3 * x 4 * x 5 < 1)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : x 2 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : x 2 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_lt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (2, 4, 5), (2, 3, 5), (2, 3, 4), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 2 3 4 5 6. -/
theorem chamber_chain_05 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h0256 : 1 < x 0 * x 2 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 2 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 2 * x 3 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 2 * x 5 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 2) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 5) (ord (show (1 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 3 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 2 * x 3 * x 1 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 2) (pos 3) (pos 1) (pos 6) (ord (show (1 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 0 * x 6 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 2 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0256
    have hh := swap_lt_of_product_gt (pos 2) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step11 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step12 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (2, 3, 5), (2, 4, 5), (3, 4, 5), (2, 3, 6), (2, 4, 6), (3, 4, 6), (2, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 2 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, (lt_trans step3 (lt_trans step4 step5)), step6, step7, (lt_trans step8 (lt_trans step9 step10)), step11, step12⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 4 5. -/
theorem chamber_chain_06 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0124 : x 0 * x 1 * x 2 * x 4 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0245 : x 0 * x 2 * x 4 * x 5 < 1)
    (h0246 : 1 < x 0 * x 2 * x 4 * x 6)
    (h1245 : 1 < x 1 * x 2 * x 4 * x 5)
    : ((fiveTriples 0 1 2 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 4 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 0) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 4) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 5 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0245
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0246
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0124
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 4), (1, 2, 5), (1, 4, 5), (2, 4, 5), (0, 4, 5), (0, 2, 5), (0, 2, 4), (0, 1, 5), (0, 1, 4), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_07 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0135 : x 0 * x 1 * x 3 * x 5 < 1)
    (h0146 : x 0 * x 1 * x 4 * x 6 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h0345 : x 0 * x 3 * x 4 * x 5 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 3 * x 2 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 2) (pos 5) (ord (show (2 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 0 * x 1 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0135
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 0) (pos 1) (ord (show (0 : Fin 7) < 1 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 0 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0345
    have hh := swap_lt_of_product_lt (pos 0) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step11 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step12 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, (lt_trans step3 (lt_trans step4 step5)), step6, step7, (lt_trans step8 (lt_trans step9 step10)), step11, step12⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_08 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0146 : x 0 * x 1 * x 4 * x 6 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h1234 : 1 < x 1 * x 2 * x 3 * x 4)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : 1 < x 1 * x 4 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : 1 < x 3 * x 4 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 5. -/
theorem chamber_chain_09 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0135 : x 0 * x 1 * x 3 * x 5 < 1)
    (h0156 : x 0 * x 1 * x 5 * x 6 < 1)
    (h0235 : x 0 * x 2 * x 3 * x 5 < 1)
    (h0236 : 1 < x 0 * x 2 * x 3 * x 6)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    : ((fiveTriples 0 1 2 3 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 3 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 0) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 0 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 1 * x 5 * x 6 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 5) (pos 6) (ord (show (5 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0135
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 5), (1, 3, 5), (2, 3, 5), (0, 3, 5), (0, 2, 5), (0, 2, 3), (0, 1, 5), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 0 1 2 3 4. -/
theorem chamber_chain_10 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0123 : x 0 * x 1 * x 2 * x 3 < 1)
    (h0125 : x 0 * x 1 * x 2 * x 5 < 1)
    (h0134 : x 0 * x 1 * x 3 * x 4 < 1)
    (h0145 : x 0 * x 1 * x 4 * x 5 < 1)
    (h0234 : x 0 * x 2 * x 3 * x 4 < 1)
    (h0235 : 1 < x 0 * x 2 * x 3 * x 5)
    (h1234 : 1 < x 1 * x 2 * x 3 * x 4)
    : ((fiveTriples 0 1 2 3 4).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : 1 < x 1 * x 4 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 2) (x 3) (x 4) := by
    have hp : 1 < x 3 * x 4 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_gt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 0) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 0 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 0) (pos 2) (ord (show (0 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 0) (x 3) (x 4) < squaredScore (x 0) (x 2) (x 4) := by
    have hp : x 0 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 0) (x 2) (x 4) < squaredScore (x 0) (x 2) (x 3) := by
    have hp : x 0 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0234
    have hh := swap_lt_of_product_lt (pos 0) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 0) (x 2) (x 3) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : 1 < x 0 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_gt (pos 0) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0125
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 0) (x 1) (x 4) := by
    have hp : x 0 * x 1 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 0) (x 1) (x 4) < squaredScore (x 0) (x 1) (x 3) := by
    have hp : x 0 * x 1 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0134
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 0) (x 1) (x 3) < squaredScore (x 0) (x 1) (x 2) := by
    have hp : x 0 * x 1 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0123
    have hh := swap_lt_of_product_lt (pos 0) (pos 1) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4), (0, 3, 4), (0, 2, 4), (0, 2, 3), (0, 1, 4), (0, 1, 3), (0, 1, 2)]
  have perm : (fiveTriples 0 1 2 3 4).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 3 4 5 6. -/
theorem chamber_chain_11 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0136 : x 0 * x 1 * x 3 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0346 : x 0 * x 3 * x 4 * x 6 < 1)
    (h1345 : x 1 * x 3 * x 4 * x 5 < 1)
    (h1346 : 1 < x 1 * x 3 * x 4 * x 6)
    (h1356 : 1 < x 1 * x 3 * x 5 * x 6)
    (h3456 : 1 < x 3 * x 4 * x 5 * x 6)
    : ((fiveTriples 1 3 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 3) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 1 * x 5 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 1 * x 3 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1345
    have hh := swap_lt_of_product_lt (pos 1) (pos 3) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 3 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 3) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 3) (x 4) (x 6) < squaredScore (x 0) (x 3) (x 6) := by
    have hp : x 3 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0346
    have hh := swap_lt_of_product_lt (pos 3) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 3) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0136
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 3) (ord (show (1 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 3) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 3 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h3456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(3, 4, 5), (1, 4, 5), (1, 3, 5), (1, 3, 4), (1, 3, 6), (1, 4, 6), (3, 4, 6), (1, 5, 6), (3, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 1 3 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 4 5 6. -/
theorem chamber_chain_12 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0246 : x 0 * x 2 * x 4 * x 6 < 1)
    (h1245 : x 1 * x 2 * x 4 * x 5 < 1)
    (h1246 : 1 < x 1 * x 2 * x 4 * x 6)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h2456 : 1 < x 2 * x 4 * x 5 * x 6)
    : ((fiveTriples 1 2 4 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : x 4 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 5 * x 2 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 2 * x 4 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 4) (pos 5) (ord (show (4 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 4 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 4) (pos 6) (ord (show (4 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0246
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 4) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2456
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 4) (ord (show (2 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 4, 5), (1, 4, 5), (1, 2, 5), (1, 2, 4), (1, 2, 6), (1, 4, 6), (2, 4, 6), (1, 5, 6), (2, 5, 6), (4, 5, 6)]
  have perm : (fiveTriples 1 2 4 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 5 6. -/
theorem chamber_chain_13 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0156 : 1 < x 0 * x 1 * x 5 * x 6)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h1235 : x 1 * x 2 * x 3 * x 5 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1256 : 1 < x 1 * x 2 * x 5 * x 6)
    (h2356 : 1 < x 2 * x 3 * x 5 * x 6)
    : ((fiveTriples 1 2 3 5 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : x 3 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : x 1 * x 5 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 5 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 3 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 3) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 5) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0156
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 5) (ord (show (0 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 5) (x 6) < squaredScore (x 2) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1256
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 5) (x 6) < squaredScore (x 3) (x 5) (x 6) := by
    have hp : 1 < x 5 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2356
    have hh := swap_lt_of_product_gt (pos 5) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 5), (1, 3, 5), (1, 2, 5), (1, 2, 3), (1, 2, 6), (1, 3, 6), (2, 3, 6), (1, 5, 6), (2, 5, 6), (3, 5, 6)]
  have perm : (fiveTriples 1 2 3 5 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 4 6. -/
theorem chamber_chain_14 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0126 : x 0 * x 1 * x 2 * x 6 < 1)
    (h0146 : 1 < x 0 * x 1 * x 4 * x 6)
    (h0236 : x 0 * x 2 * x 3 * x 6 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1236 : 1 < x 1 * x 2 * x 3 * x 6)
    (h1246 : 1 < x 1 * x 2 * x 4 * x 6)
    (h2346 : 1 < x 2 * x 3 * x 4 * x 6)
    : ((fiveTriples 1 2 3 4 6).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 6) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 6 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 6) (ord (show (3 : Fin 7) < 6 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 6) < squaredScore (x 1) (x 3) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 6) < squaredScore (x 2) (x 3) (x 6) := by
    have hp : 1 < x 3 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1236
    have hh := swap_lt_of_product_gt (pos 3) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 6) < squaredScore (x 0) (x 2) (x 6) := by
    have hp : x 2 * x 6 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0236
    have hh := swap_lt_of_product_lt (pos 2) (pos 6) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 6) < squaredScore (x 0) (x 1) (x 6) := by
    have hp : x 0 * x 6 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0126
    have hh := swap_lt_of_product_lt (pos 0) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 6) < squaredScore (x 1) (x 4) (x 6) := by
    have hp : 1 < x 1 * x 6 * x 0 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0146
    have hh := swap_lt_of_product_gt (pos 1) (pos 6) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 4) (x 6) < squaredScore (x 2) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1246
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 4) (x 6) < squaredScore (x 3) (x 4) (x 6) := by
    have hp : 1 < x 4 * x 6 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2346
    have hh := swap_lt_of_product_gt (pos 4) (pos 6) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 6), (1, 3, 6), (2, 3, 6), (1, 4, 6), (2, 4, 6), (3, 4, 6)]
  have perm : (fiveTriples 1 2 3 4 6).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

/-- An ascending chain for five indices 1 2 3 4 5. -/
theorem chamber_chain_15 (x : Fin 7 → ℝ) (pos : ∀ i, 0 < x i) (ord : StrictMono x)
    (h0125 : x 0 * x 1 * x 2 * x 5 < 1)
    (h0145 : 1 < x 0 * x 1 * x 4 * x 5)
    (h0235 : x 0 * x 2 * x 3 * x 5 < 1)
    (h1234 : x 1 * x 2 * x 3 * x 4 < 1)
    (h1235 : 1 < x 1 * x 2 * x 3 * x 5)
    (h1245 : 1 < x 1 * x 2 * x 4 * x 5)
    (h2345 : 1 < x 2 * x 3 * x 4 * x 5)
    : ((fiveTriples 1 2 3 4 5).map (tripleValue x)).Nodup := by
  have step0 : squaredScore (x 2) (x 3) (x 4) < squaredScore (x 1) (x 3) (x 4) := by
    have hp : x 3 * x 4 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 3) (pos 4) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step1 : squaredScore (x 1) (x 3) (x 4) < squaredScore (x 1) (x 2) (x 4) := by
    have hp : x 1 * x 4 * x 2 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 4) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step2 : squaredScore (x 1) (x 2) (x 4) < squaredScore (x 1) (x 2) (x 3) := by
    have hp : x 1 * x 2 * x 3 * x 4 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1234
    have hh := swap_lt_of_product_lt (pos 1) (pos 2) (pos 3) (pos 4) (ord (show (3 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step3 : squaredScore (x 1) (x 2) (x 3) < squaredScore (x 1) (x 2) (x 5) := by
    have hp : 1 < x 1 * x 2 * x 3 * x 5 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 2) (pos 3) (pos 5) (ord (show (3 : Fin 7) < 5 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step4 : squaredScore (x 1) (x 2) (x 5) < squaredScore (x 1) (x 3) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step5 : squaredScore (x 1) (x 3) (x 5) < squaredScore (x 2) (x 3) (x 5) := by
    have hp : 1 < x 3 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1235
    have hh := swap_lt_of_product_gt (pos 3) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step6 : squaredScore (x 2) (x 3) (x 5) < squaredScore (x 0) (x 2) (x 5) := by
    have hp : x 2 * x 5 * x 0 * x 3 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0235
    have hh := swap_lt_of_product_lt (pos 2) (pos 5) (pos 0) (pos 3) (ord (show (0 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step7 : squaredScore (x 0) (x 2) (x 5) < squaredScore (x 0) (x 1) (x 5) := by
    have hp : x 0 * x 5 * x 1 * x 2 < 1 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0125
    have hh := swap_lt_of_product_lt (pos 0) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step8 : squaredScore (x 0) (x 1) (x 5) < squaredScore (x 1) (x 4) (x 5) := by
    have hp : 1 < x 1 * x 5 * x 0 * x 4 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h0145
    have hh := swap_lt_of_product_gt (pos 1) (pos 5) (pos 0) (pos 4) (ord (show (0 : Fin 7) < 4 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step9 : squaredScore (x 1) (x 4) (x 5) < squaredScore (x 2) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 1 * x 2 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h1245
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 1) (pos 2) (ord (show (1 : Fin 7) < 2 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  have step10 : squaredScore (x 2) (x 4) (x 5) < squaredScore (x 3) (x 4) (x 5) := by
    have hp : 1 < x 4 * x 5 * x 2 * x 3 := by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2345
    have hh := swap_lt_of_product_gt (pos 4) (pos 5) (pos 2) (pos 3) (ord (show (2 : Fin 7) < 3 by decide)) hp
    simpa only [squaredScore, mul_comm, mul_left_comm, mul_assoc] using hh
  let ranked : List IndexTriple := [(2, 3, 4), (1, 3, 4), (1, 2, 4), (1, 2, 3), (1, 2, 5), (1, 3, 5), (2, 3, 5), (1, 4, 5), (2, 4, 5), (3, 4, 5)]
  have perm : (fiveTriples 1 2 3 4 5).Perm ranked := by decide
  have chain : (ranked.map (tripleValue x)).IsChain (· < ·) := by
    simp only [ranked, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨step0, step1, step2, step3, step4, step5, (lt_trans step6 (lt_trans step7 step8)), step9, step10⟩
  exact (perm.map _).nodup_iff.mpr ((List.isChain_iff_pairwise.mp chain).imp (fun h => ne_of_lt h))

end E827Upper
