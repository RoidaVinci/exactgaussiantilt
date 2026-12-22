module

public import GaussianTilts.LocalLog

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts.Local

/-! The score is formed from a fresh experiment independent of the test.
Averaging over these fresh draws gives the lower envelope B on D ≤ a. -/

variable {d i : ℕ} {β : Type*} {δ ξ : ℝ} {l l₀ : Space d → β → ℝ}
  {p : Pair d}

def arcScore (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β)
    (ε : Signs (rows i)) (G : MatrixSample d (rows i)) :=
  score (coeff i) (signal l δ (halfWidth d i) (bias i) (center p i j) v
    (fresh (angle d i j) p ε G)) ε

def freshLog (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :=
  ∫ ε, ∫ G, Real.log (arcScore l δ p i j v ε G) ∂columnLaw d (rows i) ∂fair (rows i)

def bound (i : ℕ) (D : ℝ) := bias i * D - 0.02*(amp i)^2

theorem coeff_pos (i : ℕ) : 0 < coeff i := Real.exp_pos _
theorem log_coeff (i : ℕ) : Real.log (coeff i) = -0.008*(amp i)^2 := by
  rw [coeff, Real.log_exp]
  ring

theorem mean_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hi : Integrable f μ) {c : ℝ} (hc : ∀ x, c ≤ f x) : c ≤ ∫ x, f x ∂μ := by
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono (integrable_const c) hi hc)

theorem mean_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hi : Integrable f μ) {c : ℝ} (hc : ∀ x, f x ≤ c) : (∫ x, f x ∂μ) ≤ c := by
  simpa only [integral_const, probReal_univ, one_smul] using
    (integral_mono hi (integrable_const c) hc)

theorem freshLog_num {D M e : ℝ} (hD : 0 < D) (hD' : D ≤ amp i)
    (hm : |M-D| ≤ 0.001) (hb : bias i*(D-M) ≤ 0.001) (he : e ≤ 0.004) :
    bound i D ≤ Real.log (coeff i) +
      (bias i*M - (bias i)^2/2*(1+M^2/(rows i:ℝ)) - e) := by
  have ha := amp_ge i
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp hm
  have hμ : 1+M^2/(rows i:ℝ) ≤ 1.51 := by
    rw [rows_real, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    have hh : |M| ≤ amp i+0.001 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [sq_le_sq.mpr (hh.trans (le_abs_self _))]
  have h₁ := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ (bias i)^2/2)
  have h₂ := pow_le_pow_left₀ (bias_pos i).le (bias_le i) 2
  rw [bound, log_coeff]
  nlinarith

theorem arcScore_pos (l : Space d → β → ℝ) (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β)
    (ε : Signs (rows i)) (G : MatrixSample d (rows i)) : 0 < arcScore l δ p i j v ε G :=
  score_pos (coeff_pos _) _ _

theorem score_measurable_comp {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (k : ℝ)
    {u : Ω → Fin m → ℝ} {ε : Ω → Signs m} (hu : Measurable u) (hε : Measurable ε) :
    Measurable (fun x => score k (u x) (ε x)) := by
  have hs : Measurable sign := measurable_of_countable _
  unfold score density signFactor
  fun_prop

theorem arcScore_measurable [MeasurableSpace β] {Ω : Type*} [MeasurableSpace Ω]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    {p : Ω → Pair d} {v : Ω → β} {ε : Ω → Signs (rows i)} {G : Ω → MatrixSample d (rows i)}
    (hp : Measurable p) (hv : Measurable v) (hε : Measurable ε) (hG : Measurable G) :
    Measurable (fun x => arcScore l δ (p x) i j (v x) (ε x) (G x)) := by
  have hc := (center_cont i j).measurable.comp hp
  have hf := (fresh_measurable (angle d i j)).comp (hp.prodMk (hε.prodMk hG))
  unfold arcScore
  apply score_measurable_comp _ _ hε
  exact signal_measurable hl δ (halfWidth d i) (bias i) hc hv hf

theorem arcTest_measurable [MeasurableSpace β] {Ω : Type*} [MeasurableSpace Ω]
    (hl : Measurable (Function.uncurry l)) (δ : ℝ) (i j : ℕ)
    {p : Ω → Pair d} {v : Ω → β} {ε : Ω → Signs (rows i)} {G : Ω → MatrixSample d (rows i)}
    (hp : Measurable p) (hv : Measurable v) (hε : Measurable ε) (hG : Measurable G) :
    Measurable (fun x => arcTest l δ (p x) i j (v x) (ε x) (G x)) := by
  have hc := (center_cont i j).measurable.comp hp
  have hf := (fresh_measurable (angle d i j)).comp (hp.prodMk (hε.prodMk hG))
  exact statistic_measurable hl δ (halfWidth d i) hc hv hε hf

theorem freshLog_measurable [MeasurableSpace β] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (i j : ℕ) :
    Measurable (fun x : Pair d × β => freshLog l δ x.1 i j x.2) := by
  have h : Measurable (fun x : ((Pair d × β) × Signs (rows i)) × MatrixSample d (rows i) =>
    Real.log (arcScore l δ x.1.1.1 i j x.1.1.2 x.1.2 x.2)) :=
    (arcScore_measurable hl δ i j measurable_fst.fst.fst measurable_fst.fst.snd
      measurable_fst.snd measurable_snd).log
  exact h.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

theorem arcLog_integrable [MeasurableSpace β] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) (ε : Signs (rows i)) :
    Integrable (fun G => Real.log (arcScore l δ p i j v ε G)) (columnLaw d (rows i)) := by
  have h : Measurable (arcScore l δ p i j v ε) := arcScore_measurable hl δ i j
    measurable_const measurable_const measurable_const measurable_id
  exact integrable_of_le_of_le h.log.aestronglyMeasurable
    (Eventually.of_forall fun G => (log_score_bounds (coeff_pos i) _ _).1)
    (Eventually.of_forall fun G => (log_score_bounds (coeff_pos i) _ _).2)
    (integrable_const _) (integrable_const _)

theorem freshLog_bounds [MeasurableSpace β] (hl : Measurable (Function.uncurry l))
    (δ : ℝ) (p : Pair d) (i j : ℕ) (v : β) :
    -0.008*(amp i)^2 ≤ freshLog l δ p i j v ∧
    freshLog l δ p i j v ≤ Real.log (coeff i*(1+2^(rows i))) := by
  rw [← log_coeff]
  constructor
  · exact mean_lower Integrable.of_finite fun ε =>
      mean_lower (arcLog_integrable hl _ _ _ _ _ ε) fun _ =>
        (log_score_bounds (coeff_pos i) _ _).1
  · exact mean_upper Integrable.of_finite fun ε =>
      mean_upper (arcLog_integrable hl _ _ _ _ _ ε) fun _ =>
        (log_score_bounds (coeff_pos i) _ _).2

variable [MeasurableSpace β] {ν : Measure β}
namespace Regular
variable (H : Regular ν l l₀ δ ξ)
include H

theorem freshLog_lower (hd : 0 < d) (hξ : ξ ≤ tol d δ) (hp : inside p)
    (hi : i ≤ lastLevel d) (j : ℕ) (v : β) (hD : arcSlope l₀ δ p i j v ≤ amp i) :
    bound i (arcSlope l₀ δ p i j v) ≤ freshLog l δ p i j v := by
  rcases le_or_gt (arcSlope l₀ δ p i j v) 0 with h | h
  · refine le_trans ?_ (freshLog_bounds H.measurable _ _ _ _ _).1
    rw [bound]
    linarith [mul_nonpos_of_nonneg_of_nonpos (bias_pos i).le h, sq_nonneg (amp i)]
  have he := H.arc_mean_error hd hp i j v
  have hb := (mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp
    (show -(radius d*halfWidth d i^2/6) ≤ -(arcSlope l₀ δ p i j v - arcMean l₀ δ p i j v) by
      linarith [(abs_le.mp he).1])) (bias_pos i).le).trans (mean_error_bias hd hi)
  refine mean_lower Integrable.of_finite (fun ε => ?_)
  exact (freshLog_num h hD (he.trans (mean_error_bound hd i)) hb
    (tol_bias hd H.δpos hξ hi)).trans
    (H.score_integral (halfWidth_pos hd i) (rows_ge i) (bias_pos i).le
      (coeff_pos i) (center p i j) (velocity p i j) v ε)

end Regular
end GaussianTilts.Local
