module

public import GaussianTilts.LocalIndex

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Finite independent tapes for the testing and scoring experiments.
The first stop exists on every tape and is bounded deterministically. -/

open scoped Classical
variable {d i j k n : ℕ} {β : Type*} {δ : ℝ} {l : Space d → β → ℝ}

abbrev Level (d : ℕ) := Fin (lastLevel d + 1)
abbrev Tests (d : ℕ) := ∀ k : Level d, Trial d k
abbrev Sheets (d : ℕ) := ∀ k : Level d, Fresh d k
abbrev testsLaw (d : ℕ) := Measure.pi fun k : Level d => trialLaw d k
abbrev sheetsLaw (d : ℕ) := Measure.pi fun k : Level d => freshLaw d k

def testAt (a : Tests d) (i : ℕ) : Trial d i :=
  if hi : i ≤ lastLevel d then a ⟨i, Nat.lt_succ_of_le hi⟩ else (0,fun _ => false,0)

def sheetAt (a : Sheets d) (i : ℕ) : Fresh d i :=
  if hi : i ≤ lastLevel d then a ⟨i, Nat.lt_succ_of_le hi⟩ else (fun _ => false,0)

@[fun_prop] theorem testAt_measurable (d i : ℕ) : Measurable (fun a : Tests d => testAt a i) := by
  by_cases hi : i ≤ lastLevel d
  · simp only [testAt, dite_eq_left hi]
    exact measurable_pi_apply _
  · simp only [testAt, dite_eq_right hi]
    exact measurable_const

@[fun_prop] theorem sheetAt_measurable (d i : ℕ) : Measurable (fun a : Sheets d => sheetAt a i) := by
  by_cases hi : i ≤ lastLevel d
  · simp only [sheetAt, dite_eq_left hi]
    exact measurable_pi_apply _
  · simp only [sheetAt, dite_eq_right hi]
    exact measurable_const

theorem sheetAt_law (hi : i ≤ lastLevel d) :
    MeasurePreserving (fun a : Sheets d => sheetAt a i) (sheetsLaw d) (freshLaw d i) := by
  simp only [sheetAt, dite_eq_left hi]
  exact measurePreserving_eval _ (⟨i, Nat.lt_succ_of_le hi⟩ : Level d)

theorem testAt_law (hi : i ≤ lastLevel d) :
    MeasurePreserving (fun a : Tests d => testAt a i) (testsLaw d) (trialLaw d i) := by
  simp only [testAt, dite_eq_left hi]
  exact measurePreserving_eval _ (⟨i, Nat.lt_succ_of_le hi⟩ : Level d)

theorem stop_exists (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (n j : ℕ) (v : β) (a : Tests d) :
    ∃ k, testAt a k ∉ passEvent l δ p k (pathIndex n j k) v := by
  exact ⟨lastLevel d, by rw [passEvent_forced _ _ _ le_rfl]; simp⟩

def firstStop (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (n j : ℕ) (v : β) (a : Tests d) :=
  Nat.find (stop_exists l δ p n j v a)

theorem firstStop_le (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (n j : ℕ) (v : β) (a : Tests d) : firstStop l δ p n j v a ≤ lastLevel d := by
  refine Nat.find_min' (stop_exists l δ p n j v a) ?_
  rw [passEvent_forced _ _ _ le_rfl]
  simp

theorem firstStop_eq (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (n j : ℕ) (v : β) (a : Tests d) (i : ℕ) :
    firstStop l δ p n j v a = i ↔
    testAt a i ∉ passEvent l δ p i (pathIndex n j i) v ∧
      ∀ k < i, testAt a k ∈ passEvent l δ p k (pathIndex n j k) v := by
  rw [firstStop, Nat.find_eq_iff]
  simp only [not_not]

def stopEvent (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) : Set (Tests d) :=
  {a | firstStop l δ p i j v a = i}

theorem firstStop_path (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (hi : i ≤ n)
    (j : ℕ) (v : β) (a : Tests d) :
    firstStop l δ p n j v a = i ↔ a ∈ stopEvent l δ p i (pathIndex n j i) v := by
  rw [stopEvent, Set.mem_ofPred_eq, firstStop_eq, firstStop_eq, path_self]
  have he (k : ℕ) (hk : k < i) :
      pathIndex i (pathIndex n j i) k = pathIndex n j k := path_path hi hk.le j
  exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by rw [he k hk]

def stageSet (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (i j : ℕ) (v : β) (k : ℕ) : Set (Trial d k) :=
  if k < i then passEvent l δ p k (pathIndex i j k) v
  else if k = i then (passEvent l δ p k j v)ᶜ else Set.univ

theorem stopEvent_pi (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    stopEvent l δ p i j v = Set.pi Set.univ (fun k : Level d => stageSet l δ p i j v k) := by
  ext1 a
  rw [stopEvent, Set.mem_ofPred_eq, firstStop_eq, path_self]
  constructor
  · rintro ⟨ht,hs⟩ ⟨k,hk⟩ _
    have hk' : k ≤ lastLevel d := Nat.le_of_lt_succ hk
    change a ⟨k,hk⟩ ∈ stageSet l δ p i j v k
    rw [show a ⟨k,hk⟩ = testAt a k by rw [testAt, dite_eq_left hk']]
    unfold stageSet
    split_ifs with h h
    · exact hs k h
    · subst k; exact ht
    · exact Set.mem_univ _
  · intro h
    have ha (k : ℕ) (hk : k ≤ lastLevel d) : testAt a k ∈ stageSet l δ p i j v k := by
      rw [testAt, dite_eq_left hk]
      exact h ⟨k,Nat.lt_succ_of_le hk⟩ (Set.mem_univ _)
    exact ⟨by simpa [stageSet] using ha i hi,
      fun k hk => by simpa [stageSet,hk] using ha k (hk.le.trans hi)⟩

variable [MeasurableSpace β]

theorem stopEvent_real (hl : Measurable (Function.uncurry l)) (δ : ℝ) (p : Pair d)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) :
    (testsLaw d).real (stopEvent l δ p i j v) = stopMass l δ p i j v := by
  rw [measureReal_def, stopEvent_pi _ _ _ hi, testsLaw, Measure.pi_pi, ENNReal.toReal_prod]
  let f := fun k => (trialLaw d k).real (stageSet l δ p i j v k)
  change (∏ k : Level d, f k.val) = _
  have he : ∏ k ∈ Finset.range (i+1), f k = ∏ k ∈ Finset.range (lastLevel d+1), f k := by
    refine Finset.prod_subset (Finset.range_mono (Nat.succ_le_succ hi)) (fun k _ hk => ?_)
    have hk' := not_lt.mp (mt Finset.mem_range.mpr hk)
    simp [f, stageSet, show ¬ k < i by omega, show k ≠ i by omega]
  rw [Fin.prod_univ_eq_prod_range, ← he, Finset.prod_range_succ, stopMass, reach]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun k hk => ?_)) ?_
  · simp only [f, stageSet, ite_eq_left (Finset.mem_range.mp hk), pass]
  · simp only [f, stageSet, lt_self_iff_false, ↓reduceIte, measureReal_compl
      (passEvent_measurable_at hl _ _ _ _ _), probReal_univ, pass]

end GaussianTilts.Local
