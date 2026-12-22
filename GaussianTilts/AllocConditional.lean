module

public import GaussianTilts.AllocWork

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! Cauchy–Schwarz is applied *after* averaging over the randomness of
one forward record. No 2r moment on the forward tape is assumed. -/

variable {A : Type*} [MeasurableSpace A] {r : ℝ}

theorem norm2_ennreal (Q : Measure A) (f : A → ℝ≥0∞) (hf : Measurable f) :
    eLpNorm f 2 Q = (∫⁻ z, f z ^ (2:ℝ) ∂Q) ^ (1/(2:ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp only [eNorm_eq_self]

theorem weighted_hoelder (Q : Measure A) {u c : A → ℝ≥0∞}
    (hu : Measurable u) (hc : Measurable c) (hr : 0 < r) :
    (∫⁻ z, u z * c z ^ r ∂Q) ^ (1/r) ≤
      eLpNorm u 2 Q ^ (1/r) * eLpNorm c (ENNReal.ofReal (2*r)) Q := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq Q Real.HolderConjugate.two_two
    hu.aemeasurable (hc.pow_const r).aemeasurable
  have hdiv : 0 ≤ 1/r := by positivity
  refine (ENNReal.rpow_le_rpow h hdiv).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hdiv, norm2_ennreal _ _ hu,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top hc.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  simp only [eNorm_eq_self,← ENNReal.rpow_mul,
    show (1/(2:ℝ)) * (1/r) = 1/(2*r) by ring,mul_comm r (2:ℝ)]

namespace Operations
variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P Q : Measure Z} {μ : Measure F} {ν : Measure R}
  {M : Operations Z F R}

theorem load_eq (M : Operations Z F R) (P : Measure Z) (μ : Measure F)
    [SFinite μ] (hr : 0 < r) :
    M.load P μ r = ∫⁻ z, M.forwardCost μ r z ^ r ∂P.withDensity (M.scoreMean μ) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ (M.scoreMean_measurable μ)
    ((M.forwardCost_measurable μ hr).pow_const _)]
  simp only [load,Pi.mul_apply,forwardCost,queryCost_pow _ _ hr,forwardMoment]

theorem ReverseLaw.scoreMean_finite [SFinite μ] [IsProbabilityMeasure ν]
    (hR : M.ReverseLaw P μ ν) : IsFiniteMeasure (P.withDensity (M.scoreMean μ)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  unfold scoreMean
  refine (lintegral_prod (μ := P) (ν := μ) _ M.measurableS.ennreal_ofReal.aemeasurable).symm.trans_lt ?_
  have hi : Integrable (fun p : Z × F => M.S p.1 p.2) (P.prod μ) := by
    simpa only [div_mul_cancel₀ _ M.kPos.ne'] using hR.integrable_score.mul_const M.K
  exact (hasFiniteIntegral_iff_ofReal (f := fun p : Z × F => M.S p.1 p.2)
    (Eventually.of_forall fun p => (M.sPos p.1 p.2).le)).mp hi.2

theorem ReverseLaw.conditional_cost [SFinite μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure Q]
    (hR : M.ReverseLaw P μ ν) (hr : 0 < r)
    (hQ : P.withDensity (M.scoreMean μ) ≪ Q) :
    M.weightedForward P μ r ≤
      eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q) 2 Q ^ (1/r) *
        eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q := by
  have := hR.scoreMean_finite
  rw [weightedForward,M.load_eq P μ hr]
  nth_rw 1 [← Measure.withDensity_rnDeriv_eq _ Q hQ]
  rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
      ((M.forwardCost_measurable μ hr).pow_const _)]
  exact weighted_hoelder Q (Measure.measurable_rnDeriv _ _) (M.forwardCost_measurable μ hr) hr

end Operations

end GaussianTilts.Allocation
