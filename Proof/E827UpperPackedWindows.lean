module

public import Proof.E827UpperHardCoordinates
public import Proof.E827UpperMaskTransfer
public import Proof.E827UpperWindowSigns

@[expose] public section

/-! Interpret a concrete eight-comparison witness at any of the twenty possible
positions of a five-point window. Six comparisons use all the other apexes. -/

namespace E827Hard

open E827Upper E827Upper.Window

def packed (v : Vars) (w : Fin 5 → Fin 7) (p : Choice) : Prop :=
  let t := w p.t
  let left (j : Fin 7) := T v j (w p.a) (w p.z)
  let right (j : Fin 7) := T v j (w p.b) (w p.c)
  let cmp (i : Fin 6) := let j := t.succAbove i
    if (decide (j < t) == p.plus) then left j < right j else right j < left j
  left t = right t ∧ cmp 0 ∧ cmp 1 ∧ cmp 2 ∧ cmp 3 ∧ cmp 4 ∧ cmp 5 ∧
    (if p.plus then L v (w p.b) + L v (w p.c) < L v (w p.a) + L v (w p.z)
      else L v (w p.a) + L v (w p.z) < L v (w p.b) + L v (w p.c))

private theorem geometricT (x : Fin 7 → ℝ) (a b c : Fin 7) :
    T (realVars x) a b c = edgeScore (realWeights x) a b c := by
  simp only [T_eq,coordS,RealModel.G,RealModel.W_eq,edgeScore,realWeights]

theorem packed_of_realizes (x : Fin 7 → ℝ) {w : Fin 5 → Fin 7} {p : Choice}
    (pos : ∀ i, 0 < x i) (h : Realizes x w p) : packed (realVars x) w p := by
  simp only [packed,geometricT,coordL,RealModel.L]
  exact ⟨h.eqScore,h.apex _ (Fin.succAbove_ne _ 0),h.apex _ (Fin.succAbove_ne _ 1),
    h.apex _ (Fin.succAbove_ne _ 2),h.apex _ (Fin.succAbove_ne _ 3),
    h.apex _ (Fin.succAbove_ne _ 4),h.apex _ (Fin.succAbove_ne _ 5),h.logOrder pos⟩

private theorem not_scores (x : Fin 7 → ℝ) (ng : ¬Good x)
    (w : Fin 5 → Fin 7) (hw : StrictMono w) :
    ¬ ((fiveTriples (w 0) (w 1) (w 2) (w 3) (w 4)).map (tripleValue x)).Nodup := by
  intro h
  apply ng
  refine ⟨OrderEmbedding.ofStrictMono w hw,?_⟩
  change (E827.fiveScores (fun i => x (w i))).Nodup
  have same (a b c : ℝ) : squaredScore a b c = E827.score a b c := by
    unfold squaredScore E827.score
    ring
  simpa only [E827.fiveScores,E827.fiveScoreTriples,fiveTriples,tripleValue,List.map_cons,List.map_nil,
    same] using h

def packedRows (v : Vars) (w : Fin 5 → Fin 7) (options : List (Fin 20)) : Prop :=
  match options with
  | [] => False
  | [k] => packed v w (optionAt k)
  | k :: j :: ks => packed v w (optionAt k) ∨ packedRows v w (j :: ks)

private theorem rows_of_mem {v : Vars} {w : Fin 5 → Fin 7} {k : Fin 20}
    (opts : List (Fin 20)) (h : k ∈ opts) (hp : packed v w (optionAt k)) : packedRows v w opts := by
  induction opts with
  | nil => simp at h
  | cons i is ih =>
    cases is with
    | nil =>
      have hi : k=i := by simpa using h
      subst i
      exact hp
    | cons j js =>
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl hp
      · exact Or.inr (ih h)

def allOptions : List (Fin 20) := List.finRange 20
def highOptions : List (Fin 20) := [2,6,10,14,18]
def lowOptions : List (Fin 20) := [3,7,11,15,19]

theorem packed_window (x : Fin 7 → ℝ) (hp : ∀ i, 0<x i) (ord : StrictMono x)
    {m : ℕ} (matched : Matches x m) (ng : ¬Good x) (w : Fin 5 → Fin 7) (hw : StrictMono w) :
    packedRows (realVars x) w (if uniformMask m w true then highOptions
      else if uniformMask m w false then lowOptions else allOptions) := by
  obtain ⟨k,hk,hhi,hlo⟩ := bad_five_has_option x hp ord (noUnitFour_of_matches hp matched)
    w hw (not_scores x ng w hw)
  apply rows_of_mem _ _ (packed_of_realizes x hp hk)
  split
  · have hh := hhi (allHigh_of_mask hp matched w hw ‹_›)
    have checked : ∀ j : Fin 20, (optionAt j).outer = true → (optionAt j).plus = false → j ∈ highOptions := by decide
    exact checked k hh.1 hh.2
  · split
    · have hh := hlo (allLow_of_mask hp matched w hw ‹_›)
      have checked : ∀ j : Fin 20, (optionAt j).outer = true → (optionAt j).plus = true → j ∈ lowOptions := by decide
      exact checked k hh.1 hh.2
    · exact List.mem_finRange k

end E827Hard
