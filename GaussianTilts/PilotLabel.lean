module

public import GaussianTilts.PilotEnergy

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Pilot

/-! A label is observable without logZ. Its centered version represents the
density of the actual Gaussian start minus the stationary reference. -/

open Transport

def fraction (b : ℝ) := Real.exp b / (1 + Real.exp b)

theorem fraction_pos (b : ℝ) : 0 < fraction b := by unfold fraction; positivity

theorem fraction_lt_one (b : ℝ) : fraction b < 1 :=
  (div_lt_one (by positivity : 0 < 1 + Real.exp b)).mpr (by linarith)

theorem fraction_le_exp (b : ℝ) : fraction b ≤ Real.exp b :=
  div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem fraction_compl (b : ℝ) : 1 - fraction b = 1 / (1 + Real.exp b) := by
  unfold fraction
  field_simp
  ring

theorem fraction_neg (b : ℝ) : fraction (-b) = 1 - fraction b := by
  rw [fraction_compl, fraction, Real.exp_neg]
  field_simp
  ring

theorem fraction_mono : Monotone fraction := by
  intro x y h
  rw [fraction, fraction, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.exp_le_exp.mpr h]

variable {d : ℕ} {L ξ a : ℝ} {f u : Space d → ℝ}

def label (f : Space d → ℝ) (a : ℝ) (x : Space d) := fraction (f x - a)
def signal (f : Space d → ℝ) (a : ℝ) (x : Space d) :=
  fraction (logZ f - a) - label f a x
def labelProbability (f : Space d → ℝ) (L a : ℝ) (n : ℕ) :=
  ∫ x, walk f L a (label f a) n x ∂gaussian d

theorem label_bm (hf : Measurable f) (a : ℝ) : BM (label f a) := by
  refine ⟨by unfold label fraction; fun_prop, 1, fun x => ?_⟩
  rw [label, abs_of_pos (fraction_pos _)]
  exact (fraction_lt_one _).le

theorem signal_bm (hf : Measurable f) (a : ℝ) : BM (signal f a) :=
  (bm_const _).sub (label_bm hf a)

theorem prior_total (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    (∫ _x, (1:ℝ) ∂prior f a) = 1 + Real.exp (logZ f-a) := by
  have := hf.probability
  rw [prior, nu_integral (integrable_const _) (integrable_const _)]
  simp

theorem weighted_signal (f : Space d → ℝ) (a : ℝ) (x : Space d) :
    weight f a x * signal f a x = 1 - (1 - fraction (logZ f-a)) * weight f a x := by
  have h : weight f a x * (1 - label f a x) = 1 := by
    rw [weight, exp_soft, label, fraction_compl, mul_one_div, div_self (by positivity)]
  unfold signal
  linarith

theorem signal_integral (hf : IsObserved (L^2) ξ f) (a : ℝ) (hu : BM u) :
    (∫ x, signal f a x * u x ∂prior f a) =
      (∫ x, u x ∂gaussian d) - (1-fraction (logZ f-a)) * ∫ x, u x ∂prior f a := by
  rw [prior_integral hf, prior_integral hf, ← integral_const_mul,
    ← integral_sub (hu.int _) ((hu.int_mul (weight_integrable hf a)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← mul_assoc, weighted_signal]
  ring

theorem signal_centered (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    (∫ x, signal f a x ∂prior f a) = 0 := by
  have h := signal_integral hf a (bm_const 1)
  rw [prior_total hf, fraction_compl, div_mul_cancel₀ _ (by positivity)] at h
  simpa using h

theorem signal_second (hf : IsObserved (L^2) ξ f) (a : ℝ) :
    second (prior f a) (signal f a) ≤ fraction (logZ f - a) := by
  have hv := signal_bm hf.1 a
  have h := signal_integral hf a hv
  rw [signal_centered hf, mul_zero, sub_zero] at h
  simp_rw [← pow_two] at h
  rw [second, h]
  exact (integral_mono (hv.int _) (integrable_const _) (fun x =>
    sub_le_self _ (fraction_pos _).le)).trans_eq (by simp)

theorem walk_signal (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    walk f L a (signal f a) n =
      fun x => fraction (logZ f - a) - walk f L a (label f a) n x :=
  walk_const_sub hL hf a _ (label_bm hf.1 a) n

theorem walk_signal_centered (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    (∫ x, walk f L a (signal f a) n x ∂prior f a) = 0 := by
  rw [walk_stationary hL hf a (signal_bm hf.1 a), signal_centered hf]

theorem mean_signal (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    (∫ x, walk f L a (signal f a) n x ∂gaussian d) =
      fraction (logZ f-a) - labelProbability f L a n := by
  rw [walk_signal hL hf, integral_sub (integrable_const _)
    (((label_bm hf.1 a).walk hL hf a n).int _)]
  simp [labelProbability]

theorem label_gap (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    fraction (logZ f-a) - labelProbability f L a n =
      ∫ x, signal f a x * walk f L a (signal f a) n x ∂prior f a := by
  rw [signal_integral hf a ((signal_bm hf.1 a).walk hL hf a n),
    walk_signal_centered hL hf, mean_signal hL hf, mul_zero, sub_zero]

theorem label_upper (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    labelProbability f L a n ≤ fraction (logZ f-a) :=
  sub_nonneg.mp ((label_gap hL hf a n).symm ▸ walk_positive hL hf a (signal_bm hf.1 a) n)

theorem label_gap_means (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    fraction (logZ f-a) - labelProbability f L a n =
      fraction (logZ f-a) * ((∫ x, walk f L a (signal f a) n x ∂gaussian d) -
        ∫ x, walk f L a (signal f a) n x ∂target f) := by
  have := hf.probability
  have hu := (signal_bm hf.1 a).walk hL hf a n
  have he := walk_signal_centered hL hf a n
  rw [prior, nu_integral (hu.int _) (hu.int _)] at he
  rw [← mean_signal hL hf, fraction]
  field_simp
  linarith

theorem label_sq_le_second (hL : 1 ≤ L) (hf : IsObserved (L^2) ξ f) (a : ℝ) (n : ℕ) :
    (fraction (logZ f-a) - labelProbability f L a n)^2 ≤
      second (prior f a) (walk f L a (signal f a) n) := by
  have := hf.probability
  have hu := (signal_bm hf.1 a).walk hL hf a n
  rw [← mean_signal hL hf, second, prior, nu_integral (hu.sq.int _) (hu.sq.int _)]
  exact hu.mean_sq.trans (le_add_of_nonneg_right
    (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => sq_nonneg _)))

/-- The one-sided label test from the true start, including its factor p. -/
theorem label_test (hL : 1 ≤ L) (hξ : ξ ≤ 1) (hf : IsObserved (L^2) ξ f)
    (ha : 0 ≤ logZ f - a) {n : ℕ} (hn : 0 < n) :
    0 ≤ fraction (logZ f-a) - labelProbability f L a n ∧
    fraction (logZ f-a) - labelProbability f L a n ≤ fraction (logZ f-a) *
      √(traceBound L (logZ f-a) * L^2 / n) := by
  refine ⟨sub_nonneg.mpr (label_upper hL hf _ _), ?_⟩
  have hv := signal_bm hf.1 a
  have hu := hv.walk hL hf a n
  obtain ⟨hg,hb⟩ := walk_regular hL hf a hv hn
  obtain ⟨T,hT,hmap,htrace⟩ := trace_theorem hL hξ hf
  have ht := htrace _ ha _ hg hb
  rw [label_gap_means hL hf, ← hmap, integral_map hT.aemeasurable hu.meas.aestronglyMeasurable]
  apply mul_le_mul_of_nonneg_left _ (fraction_pos _).le
  apply Real.le_sqrt_of_sq_le
  rw [sub_sq_comm, ← integral_sub ((hu.comp hT).int _) (hu.int _)]
  refine ((hu.comp hT).sub hu).mean_sq.trans (ht.trans ?_)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (traceBound_positive hL).le
  refine (walk_energy hL hf a hv hn).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
    ((signal_second hf a).trans (fraction_lt_one _).le)) (by positivity)

end GaussianTilts.Pilot
