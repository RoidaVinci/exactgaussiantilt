module
public import GaussianTilts.BalancedRouteMap

@[expose] public section

/-! The score conditional on the ordinary pool, including the random anchor and interval. -/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Arc

variable {d : ℕ} {f : E d → ℝ}

variable (hd : 0 < d) (hf : Measurable f)

theorem output_le (f : E d → ℝ) (z : Pool d) (t : Forward d) :
    output f (z,t) ≤ budget fast (limit (pair z t.1)+2) 0 :=
  (score_bounds fast_basic f (pair z t.1) t.2.2 _ _ t.2.1 0).2

theorem log_le_output (f : E d → ℝ) (x : Scene d) :
    |log (output f x)| ≤ output f x := by
  have hp := output_floor f x
  rw [abs_of_nonneg (log_nonneg (by linarith))]
  linarith [log_le_sub_one_of_pos (by linarith : 0 < output f x)]

include hd hf in
theorem output_int (z : Pool d) :
    Integrable (fun t => output f (z,t)) (forwardLaw d) := by
  let := forward_probability hd
  let B (a : Fin 16) := budget fast (limit (pair z a)+2) 0
  refine (integrable_const (∑ a, B a)).mono'
    ((output_meas hf).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 4.65).trans (output_floor _ _))]
  exact (output_le _ _ _).trans (Finset.single_le_sum (f := B)
    (fun a _ => budget_nonneg fast_basic _ _) (Finset.mem_univ t.1))

include hd hf in
theorem output_log_int (z : Pool d) :
    Integrable (fun t => log (output f (z,t))) (forwardLaw d) := by
  refine (output_int hd hf z).mono'
    ((output_meas hf).comp (measurable_const.prodMk measurable_id)).log.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact log_le_output _ _

include hd hf in
theorem output_expectation (z : Pool d) :
    (∫ u, log (output f (z,u)) ∂forwardLaw d) =
      expectedLog fast f z.1 z.2 (fun a => limit (pair z a)) := by
  let : NeZero (intervals d) := ⟨(intervals_pos hd).ne'⟩
  have hi := output_log_int hd hf z
  rw [integral_prod _ hi,fair_expect]
  unfold expectedLog
  refine Finset.expect_congr rfl fun a _ => ?_
  have hm : Integrable (fun r : Route d => log (output f (z,a,r))) (routeLaw d) := by
    refine (integrable_const (budget fast (limit (pair z a)+2) 0)).mono'
      ((output_meas hf).comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).log.aestronglyMeasurable
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs]
    exact (log_le_output _ _).trans (output_le _ _ _)
  rw [integral_prod _ hm,fair_expect]
  rfl

include hd in
theorem forward_log (rearrange : Ehrhard) (comparison : Pinelis)
    (hl : Lip 1 f) (z : Pool d) (hh : high f z) :
    log (residual f z) ≤ ∫ u, log (output f (z,u)) ∂forwardLaw d := by
  have h := lip_one hl
  rw [output_expectation hd h.continuous.measurable,residual,
    max_eq_left (sub_nonneg.mpr (exp_le_exp.mpr hh.le))]
  exact fast_record rearrange comparison hd h z.1 z.2 (fun a => limit_covers _) hh

end GaussianTilts.Paper.Balanced.Wrapper
