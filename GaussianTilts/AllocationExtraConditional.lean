module

public import GaussianTilts.AllocConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Allocation

/-! In the Cauchy–Schwarz assertion of Lemma 9, the dominating measure need
not be normalized. First take any measurable density sP = uQ. Then apply
the Radon–Nikodym identity, in particular to any σ-finite dominating law. -/

variable {Z F R : Type*} [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P Q : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}

theorem cost_of_density {A : Measure Z} {u C : Z → ℝ≥0∞} (hu : Measurable u)
    (h : Q.withDensity u = A) (hC : Measurable C) (hr : 0 < r) :
    (∫⁻ z, C z ^ r ∂A) ^ (1/r) ≤
      eLpNorm u 2 Q ^ (1/r) * eLpNorm C (ENNReal.ofReal (2*r)) Q := by
  rw [← h,lintegral_withDensity_eq_lintegral_mul _ hu (hC.pow_const _)]
  exact weighted_hoelder Q hu hC hr

namespace Operations
variable {M : Operations Z F R} [SFinite μ]

theorem conditional_cost_of_density (hr : 0 < r)
    {u : Z → ℝ≥0∞} (hu : Measurable u)
    (h : Q.withDensity u = P.withDensity (M.scoreMean μ)) :
    M.weightedForward P μ r ≤
      eLpNorm u 2 Q ^ (1/r) * eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q := by
  rw [weightedForward,M.load_eq P μ hr]
  exact cost_of_density hu h (M.forwardCost_measurable μ hr) hr

theorem conditional_cost_of_ac (hr : 0 < r)
    [(P.withDensity (M.scoreMean μ)).HaveLebesgueDecomposition Q]
    (hQ : P.withDensity (M.scoreMean μ) ≪ Q) :
    M.weightedForward P μ r ≤
      eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q) 2 Q ^ (1/r) *
        eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q :=
  conditional_cost_of_density hr (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ Q hQ)

theorem ReverseLaw.conditional_cost_sigmaFinite [IsProbabilityMeasure ν] [SigmaFinite Q]
    (hR : M.ReverseLaw P μ ν) (hr : 0 < r) (hQ : P.withDensity (M.scoreMean μ) ≪ Q) :
    M.weightedForward P μ r ≤
      eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q) 2 Q ^ (1/r) *
        eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q := by
  have := hR.scoreMean_finite
  exact conditional_cost_of_ac hr hQ

end Operations

end GaussianTilts.Allocation
