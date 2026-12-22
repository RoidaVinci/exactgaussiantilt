module

public import GaussianTilts.LocalScore

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! Actual test trials, including the independent continuous threshold.
The truncation of the uniform coordinate outside [0,1] changes no probability
and allows the threshold range to hold for every tape. -/

variable {d i : ℕ} {β : Type*} {δ ξ : ℝ} {l l₀ : Space d → β → ℝ} {p : Pair d}

def unitLaw := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
instance unitLaw_probability : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw]⟩

theorem unitLaw_pass {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    unitLaw (Set.Ioc 0 u) = ENNReal.ofReal u := by
  rw [unitLaw, Measure.restrict_apply measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right hu.2), Real.volume_Ioc, sub_zero]

def threshold (u : ℝ) := 0.78+0.04*(max 0 (min 1 u))

theorem threshold_bounds (u : ℝ) : 0.78 ≤ threshold u ∧ threshold u ≤ 0.82 := by
  have hu : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold threshold
  constructor <;> linarith [le_max_left (0:ℝ) (min 1 u)]

theorem threshold_uniform :
    ∀ᵐ u ∂unitLaw, threshold u = 0.78+0.04*u := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with u hu
  rw [threshold, min_eq_right hu.2, max_eq_right hu.1.le]

@[fun_prop] theorem threshold_measurable : Measurable threshold := by unfold threshold; fun_prop

abbrev Fresh (d i : ℕ) := Signs (rows i) × MatrixSample d (rows i)
abbrev Trial (d i : ℕ) := ℝ × Fresh d i
abbrev freshLaw (d i : ℕ) := (fair (rows i)).prod (columnLaw d (rows i))
abbrev trialLaw (d i : ℕ) := unitLaw.prod (freshLaw d i)

/-- Passing the test means continuing to the next level. -/
def passEvent (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    Set (Trial d i) :=
  {a | i < lastLevel d ∧ threshold a.1 * amp i < arcTest l δ p i j v a.2.1 a.2.2}

def pass (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  (trialLaw d i).real (passEvent l δ p i j v)

theorem pass_nonneg (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    0 ≤ pass l δ p i j v := measureReal_nonneg
theorem pass_le_one (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    pass l δ p i j v ≤ 1 := measureReal_le_one

theorem passEvent_forced (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) {i : ℕ}
    (hi : lastLevel d ≤ i) (j : ℕ) (v : β) : passEvent l δ p i j v = ∅ := by
  simp [passEvent, not_lt.mpr hi]

theorem pass_forced (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) {i : ℕ}
    (hi : lastLevel d ≤ i) (j : ℕ) (v : β) : pass l δ p i j v = 0 := by
  simp [pass, passEvent_forced _ _ _ hi]

variable [MeasurableSpace β]

theorem passEvent_measurable {Ω : Type*} [MeasurableSpace Ω]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    {p : Ω → Pair d} {v : Ω → β} {a : Ω → Trial d i}
    (hp : Measurable p) (hv : Measurable v) (ha : Measurable a) :
    MeasurableSet {x | a x ∈ passEvent l δ (p x) i j (v x)} :=
  (MeasurableSet.const _).inter (measurableSet_lt
    ((threshold_measurable.comp ha.fst).mul_const (amp i))
    (arcTest_measurable hl δ i j hp hv ha.snd.fst ha.snd.snd))

theorem passEvent_measurable_at (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) : MeasurableSet (passEvent l δ p i j v) :=
  passEvent_measurable hl δ i j measurable_const measurable_const measurable_id

theorem pass_measurable (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ) :
    Measurable (fun x : Pair d × β => pass l δ x.1 i j x.2) := by
  have hm : MeasurableSet {x : (Pair d × β) × Trial d i |
      x.2 ∈ passEvent l δ x.1.1 i j x.1.2} :=
    passEvent_measurable hl δ i j measurable_fst.fst measurable_fst.snd measurable_snd
  exact (measurable_measure_prodMk_left (ν := trialLaw d i) hm).ennreal_toReal

theorem trial_upper {A : Set (Trial d i)} (hA : MeasurableSet A) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ u ε, (columnLaw d (rows i)).real {G | (u,ε,G) ∈ A} ≤ r) :
    (trialLaw d i).real A ≤ r := by
  rw [← ENNReal.ofReal_le_ofReal_iff hr, ofReal_measureReal, Measure.prod_apply hA]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal r) (fun u => ?_)) (by simp)
  rw [Measure.prod_apply (measurable_prodMk_left hA)]
  refine le_trans (lintegral_mono (g := fun _ => ENNReal.ofReal r) (fun ε => ?_)) (by simp)
  have ht := ENNReal.ofReal_mono (h u ε)
  rw [ofReal_measureReal] at ht
  exact ht

namespace Regular
variable {ν : Measure β} (H : Regular ν l l₀ δ ξ)
include H

theorem pass_rare (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β)
    (hD : arcSlope l₀ δ p i j v ≤ 0.62*amp i) :
    pass l δ p i j v ≤
      Real.exp (- (0.15*amp i + (0.62*amp i - arcSlope l₀ δ p i j v))^2 / 2) := by
  have ha := amp_ge i
  refine trial_upper (passEvent_measurable_at H.measurable _ _ _ _ _)
    (Real.exp_pos _).le (fun u ε => ?_)
  refine le_trans (measureReal_mono ?_) (H.arc_upper_tail hd hξ hp hi j v ε (by linarith))
  intro G h
  change 0.15*amp i + (0.62*amp i - arcSlope l₀ δ p i j v) + 0.01 ≤ _
  have ht : threshold u * amp i < arcTest l δ p i j v ε G := h.2
  linarith [mul_le_mul_of_nonneg_right (threshold_bounds u).1 (amp_pos i).le]

theorem stop_rare (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i < lastLevel d) (j : ℕ) (v : β)
    (hD : amp i ≤ arcSlope l₀ δ p i j v) :
    1-pass l δ p i j v ≤
      Real.exp (- (0.17*amp i + (arcSlope l₀ δ p i j v - amp i))^2 / 2) := by
  have ha := amp_ge i
  have hm := passEvent_measurable_at H.measurable δ p i j v
  rw [pass, ← probReal_univ (μ := trialLaw d i), ← measureReal_compl hm]
  refine trial_upper hm.compl (Real.exp_pos _).le (fun u ε => ?_)
  refine le_trans (measureReal_mono ?_) (H.arc_lower_tail hd hξ hp hi.le j v ε (by linarith))
  intro G h
  change 0.17*amp i + (arcSlope l₀ δ p i j v - amp i) + 0.01 ≤ _
  have ht : arcTest l δ p i j v ε G ≤ threshold u * amp i :=
    le_of_not_gt (fun h' => h ⟨hi,h'⟩)
  linarith [mul_le_mul_of_nonneg_right (threshold_bounds u).2 (amp_pos i).le]

end Regular
end GaussianTilts.Local
