module

public import GaussianTilts.StepBatch

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {m : ℕ}

namespace Sensor
variable (p : Sensor d Ω)

theorem prob_sum (t : Batch d Ω m) :
    ∑ i, ENNReal.ofReal (p.prob i t) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (p.prob_pos i t).le),
    p.sum_prob,ENNReal.ofReal_one]

theorem ratio_sum (t : Batch d Ω m) :
    ∑ _ : Index m, ENNReal.ofReal (p.prob none t) = ENNReal.ofReal (p.R t) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (p.prob_pos none t).le),p.R_prob]
  simp [Index]

/-- Draw iid pilot slots, choose an index proportionally to its weight, and
swap the entire slot into the distinguished position. Even the unselected
pilot records have the required joint distribution. -/
theorem exchange (μ : Measure Ω) [IsProbabilityMeasure μ] {ψ : Batch d Ω m → ℝ≥0∞}
    (hψ : Measurable ψ) :
    (∫⁻ t, ∑ i, ENNReal.ofReal (p.prob i t) * ψ (swap i t) ∂batchLaw d μ m) =
      ∫⁻ t, ENNReal.ofReal (p.R t) * ψ t ∂batchLaw d μ m := by
  have h (i : Index m) :
      (∫⁻ t, ENNReal.ofReal (p.prob i t) * ψ (swap i t) ∂batchLaw d μ m) =
      ∫⁻ t, ENNReal.ofReal (p.prob none t) * ψ t ∂batchLaw d μ m := by
    have ht := (swap_law d μ i).lintegral_comp
      ((p.prob_meas none).ennreal_ofReal.mul hψ)
    simpa only [Pi.mul_apply,p.prob_swap] using ht
  rw [lintegral_finsetSum (f := fun i t => ENNReal.ofReal (p.prob i t) * ψ (swap i t)) _ (fun i _ =>
    (p.prob_meas i).ennreal_ofReal.mul (hψ.comp (swap_meas i)))]
  simp_rw [h]
  rw [← lintegral_finsetSum (f := fun (_ : Index m) t => ENNReal.ofReal (p.prob none t) * ψ t) _ (fun (_ : Index m) _ =>
    (p.prob_meas none).ennreal_ofReal.mul hψ)]
  simp_rw [← Finset.sum_mul,p.ratio_sum]

theorem R_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (m : ℕ) :
    (∫ t, p.R t ∂batchLaw d μ m) = 1 := by
  have h := p.exchange μ (ψ := fun _ : Batch d Ω m => 1) measurable_const
  simp only [mul_one,p.prob_sum, lintegral_const, measure_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun t => (p.R_pos t).le) p.R_meas.aestronglyMeasurable, ← h]
  simp

theorem flag_integrable (P : Measure (Slot d Ω)) [IsFiniteMeasure P] :
    Integrable p.flag P := (integrable_const _).indicator p.request_meas

theorem central_trigger (m : ℕ) (hg : Small n g) (hn : 24 ≤ n) (h : p.accurate μ n g) :
    Integrable (fun t => p.R t * p.flag (t none)) (batchLaw d μ m) ∧
    (∫ t, p.R t * p.flag (t none) ∂batchLaw d μ m) ≤
      Real.exp 2 * lossRate * Real.exp (-n/64) := by
  have hi := ((first_law d μ m).integrable_comp p.flag_meas.aestronglyMeasurable).mpr
    (p.flag_integrable _)
  have hj := hi.const_mul (Real.exp 2)
  have hle (t : Batch d Ω m) :
      p.R t * p.flag (t none) ≤ Real.exp 2 * p.flag (t none) :=
    mul_le_mul_of_nonneg_right (p.R_upper t) (p.flag_nonneg _)
  have hI : Integrable (fun t => p.R t * p.flag (t none)) (batchLaw d μ m) :=
    hj.mono' (p.R_meas.mul (p.flag_meas.comp
      (measurable_pi_apply none))).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p.R_pos _).le (p.flag_nonneg _))]
      exact hle t)
  refine ⟨hI,(integral_mono hI hj hle).trans ?_⟩
  rw [integral_const_mul,Function.comp_def,
    Allocation.reindex_integral (first_law d μ m) p.flag_meas, mul_assoc]
  exact mul_le_mul_of_nonneg_left (trigger hg hn h) (Real.exp_pos _).le

end Sensor
end Step
end GaussianTilts
