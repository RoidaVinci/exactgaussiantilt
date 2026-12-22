module

public import GaussianTilts.AllocConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Allocation lemma. The integer order, distribution of the random tape and
all constants below are chosen independently of the unknown oracle. -/

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {r K₀ z₀ : ℝ}

/-- Half the even exponent p. -/
def order (r : ℝ) := ⌈2*r⌉₊ + 1

theorem order_pos (r : ℝ) : 0 < order r := Nat.succ_pos _

theorem order_large (r : ℝ) : 2*r < (order r : ℝ) := by
  have h := Nat.le_ceil (2*r)
  unfold order
  push_cast
  linarith

abbrev RunTape (R F : Type*) := ℕ → Tape R F

abbrev runLaw (ν : Measure R) (μ : Measure F) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (r : ℝ) : Measure (RunTape R F) := by
  have := tapeLaw_probability ν μ (order_pos r)
  exact Restart.stream (tapeLaw ν μ (order r))

theorem runLaw_probability (ν : Measure R) (μ : Measure F)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (r : ℝ) :
    IsProbabilityMeasure (runLaw ν μ r) := by
  have := tapeLaw_probability ν μ (order_pos r)
  unfold runLaw
  infer_instance

def costConstant (r K₀ z₀ : ℝ) :=
  (r * K₀ * W (order r) / z₀) * (2 + Operations.fillFactor (order r) r)

theorem costConstant_pos (hr : 1 ≤ r) (hK : 0 < K₀) (hz : 0 < z₀) :
    0 < costConstant r K₀ z₀ := by
  have hr' : 0 < r := by linarith
  have hW := W_pos (order_pos r)
  have hF := Operations.fillFactor_nonneg (order_pos r) r
  unfold costConstant
  positivity

private theorem bound_components (x y : ℝ≥0∞) {a : ℝ} (ha : 0 ≤ a) :
    x + 2 + ENNReal.ofReal a * y ≤ ENNReal.ofReal (2+a) * (1+x+y) := by
  have h2 : (2:ℝ≥0∞) ≤ ENNReal.ofReal (2+a) := by
    simpa using ENNReal.ofReal_mono (le_add_of_nonneg_right ha : (2:ℝ) ≤ 2 + a)
  have h1 : (1:ℝ≥0∞) ≤ ENNReal.ofReal (2+a) := le_trans (by norm_num) h2
  have h3 : ENNReal.ofReal a ≤ ENNReal.ofReal (2+a) := ENNReal.ofReal_mono (by linarith)
  rw [add_comm x, mul_add, mul_add, mul_one]
  exact add_le_add (add_le_add h2 ((one_mul x).symm.trans_le (mul_le_mul_left h1 x)))
    (mul_le_mul_left h3 y)

namespace Operations

variable (M : Operations Z F R)

/-- The first successful state, and work on every attempt through that success. -/
def sample (r : ℝ) := Restart.report (M.event (order r)) M.output
def queries (r : ℝ) := Restart.count (M.event (order r)) M.work
def halts (r : ℝ) := Restart.stops (M.event (order r))

theorem sample_measurable (r : ℝ) : Measurable (M.sample r) :=
  Restart.report_measurable (M.event_measurable _) M.output_measurable

theorem queries_measurable (r : ℝ) : Measurable (M.queries r) :=
  Restart.count_measurable (M.event_measurable _) M.work_measurable

theorem halts_measurable (r : ℝ) : MeasurableSet (M.halts r) :=
  Restart.stops_measurable (M.event_measurable _)

variable {M}

theorem ReverseLaw.halts_ae (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ) (r : ℝ) :
    ∀ᵐ t ∂runLaw ν μ r, t ∈ M.halts r := by
  have := tapeLaw_probability ν μ (order_pos r)
  have hp := (hR.event_probability hL (order_pos r)).trans_ne
    (ENNReal.ofReal_ne_zero_iff.mpr (hR.success_pos hL (order_pos r)))
  exact Restart.stops_ae _ (M.event_measurable _) hp

theorem ReverseLaw.exact (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ) (r : ℝ) :
    (runLaw ν μ r).map (M.sample r) = M.targetLaw P := by
  have := tapeLaw_probability ν μ (order_pos r)
  have he := hR.event_probability hL (order_pos r)
  have hp := he.trans_ne
    (ENNReal.ofReal_ne_zero_iff.mpr (hR.success_pos hL (order_pos r)))
  refine (Restart.report_law _ (M.event_measurable _) hp M.output_measurable).trans ?_
  rw [hR.accepted_scaled hL (order_pos r),← he, smul_smul,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _),one_smul]

omit [IsProbabilityMeasure P] in
theorem restart_factor (hr : 1 ≤ r) (hK : M.K ≤ K₀)
    (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P) :
    r / M.successProb P (order r) ≤ r * K₀ * W (order r) / z₀ := by
  have hK' := M.kPos
  have hr' : 0 < r := by linarith
  have hW := W_pos (order_pos r)
  rw [successProb,div_div_eq_mul_div,← mul_assoc]
  exact div_le_div₀ (by have := hK'.trans_le hK; positivity) (by gcongr) hz hZ

theorem ReverseLaw.query_bound (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hr : 1 ≤ r) (hK : M.K ≤ K₀) (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P) :
    queryCost (runLaw ν μ r) (M.queries r) r ≤ ENNReal.ofReal (costConstant r K₀ z₀) *
      (1 + queryCost ν M.reverseWork r + M.weightedForward P μ r) := by
  have := tapeLaw_probability ν μ (order_pos r)
  have hA := Restart.cost_bound (M.event_measurable _) M.work_measurable
    (hR.success_pos hL (order_pos r)) (hR.event_probability hL (order_pos r)) hr
  have hB := (hR.trial_cost hr (order_large r)).trans
    (bound_components _ _ (fillFactor_nonneg (order_pos r) r))
  have hr' : 0 < r := by linarith
  have hK' := M.kPos.trans_le hK
  have hW := W_pos (order_pos r)
  rw [costConstant,ENNReal.ofReal_mul (by positivity),mul_assoc]
  exact hA.trans (mul_le_mul' (ENNReal.ofReal_mono (restart_factor hr hK hz hZ)) hB)

/-- Allocation, including the mixed conditional-cost estimate for any
dominating law Q. This is a measurable sampler on a fixed random tape.
ReverseLaw is the one-record identity, before any allocation or restart. -/
theorem allocation (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hr : 1 ≤ r) (hK : M.K ≤ K₀) (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P) :
    IsProbabilityMeasure (M.targetLaw P) ∧
    (∀ᵐ t ∂runLaw ν μ r, t ∈ M.halts r) ∧
    (runLaw ν μ r).map (M.sample r) = M.targetLaw P ∧
    queryCost (runLaw ν μ r) (M.queries r) r ≤ ENNReal.ofReal (costConstant r K₀ z₀) *
      (1 + queryCost ν M.reverseWork r + M.weightedForward P μ r) ∧
    ∀ (Q : Measure Z) [IsProbabilityMeasure Q], P.withDensity (M.scoreMean μ) ≪ Q →
      M.weightedForward P μ r ≤
        eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q) 2 Q ^ (1/r) *
          eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q := by
  exact ⟨hR.target_probability hL (order_pos r),hR.halts_ae hL r,hR.exact hL r,
    hR.query_bound hL hr hK hz hZ, fun _ _ hQ => hR.conditional_cost (by linarith) hQ⟩

end Operations

end GaussianTilts.Allocation
