module

public import GaussianTilts.LatencyHighCost
public import GaussianTilts.UnitSampler

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Latency

open Paper (E Lip)
open Paper.Search (H base)
open Bounded

namespace PairMass
variable {d : ℕ} {L : ℝ} {f : E d → ℝ}

/-- The unknown normalization enters only the proof of the success
probability. Its logarithm is nonnegative by Jensen and sign reversal. -/
def total (f : E d → ℝ) := xp (logZ f + logZ (-f))

theorem total_ge (hf : IsInput L f) : 1 ≤ total f :=
  xp_one (UnitSampler.lower (hf.observed le_rfl (ξ:=0) le_rfl))

theorem first (hf : IsInput L f) :
    ((base d).tilted (H f)).map Prod.fst = GaussianTilts.target f := by
  have hn : IsInput L (-f) := LipschitzWith.neg hf
  have h := isProbabilityMeasure_tilted hn.integrable_exp
  have he : H f = fun z => f z.1 + (-f) z.2 := by
    funext z
    exact sub_eq_add_neg _ _
  rw [he,base,Allocation.tilted_prod hf.measurable hn.measurable,
    Measure.map_fst_prod,measure_univ,one_smul]
  rfl

theorem partition (hf : IsInput L f) :
    (∫ z, exp (H f z) ∂base d) = exp (logZ f + logZ (-f)) := by
  have hn : IsInput L (-f) := LipschitzWith.neg hf
  have he : H f = fun z => f z.1 + (-f) z.2 := by
    funext z
    exact sub_eq_add_neg _ _
  rw [he,exp_add,logZ,logZ,exp_log (integral_exp_pos hf.integrable_exp),
    exp_log (integral_exp_pos hn.integrable_exp)]
  simp_rw [exp_add]
  exact integral_prod_mul (fun x => exp (f x)) (fun y => exp ((-f) y))

theorem marginal (hf : IsInput L f) {T : Set (E d)} (hT : MeasurableSet T) :
    (∫⁻ z in Prod.fst ⁻¹' T, xp (H f z) ∂base d) = total f * GaussianTilts.target f T := by
  rw [← first hf,Measure.map_apply measurable_fst hT,Measure.tilted,
    withDensity_apply _ (measurable_fst hT),total,← lintegral_const_mul' _ _ (xp_ne_top _)]
  refine lintegral_congr fun z => ?_
  rw [partition hf,xp,xp,← ENNReal.ofReal_mul (exp_pos _).le,mul_div_cancel₀ _ (exp_pos _).ne']

end PairMass

end GaussianTilts.Latency
