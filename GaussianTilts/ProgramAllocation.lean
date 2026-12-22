module

public import GaussianTilts.ProgramAllocationRun

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts

/-! Allocation compiled to the paper's scalar-query Policy. The single
standard Gaussian seed is decoded with a law independent of the scalar
oracle. An instance of Routines is fixed before specifying the oracle. -/

namespace Allocation.Routines
open scoped Program

variable {d : ℕ} {Z : Type} [MeasurableSpace Z] [Nonempty Z]
  {F R : Type*} [MeasurableSpace F] [MeasurableSpace R]
  [StandardBorelSpace F] [StandardBorelSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R}
  [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {M : Operations Z F R} {D : Routines (Space d) Z F R}
  {f : Space d → ℝ} {r K₀ z₀ : ℝ}

/-- The queried function, target, forward and reverse laws do not occur
among the compiler arguments. Only the three programs and their fresh tape
laws enter, in addition to the requested moment order. -/
def policy (D : Routines (Space d) Z F R) (ν : Measure R) (μ : Measure F)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (r : ℝ) : Policy d Z := by
  have := runLaw_probability ν μ r
  exact (D.sampler r).compile (runLaw ν μ r)

theorem Implements.terminates (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ) (r : ℝ) :
    ∀ᵐ t ∂seedLaw, (D.policy ν μ r).Terminates f t := by
  have := runLaw_probability ν μ r
  exact Program.compile_terminates (hD.sampler_ae hf hR hL r)

theorem Implements.exact (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ) (r : ℝ) :
    seedLaw.map ((D.policy ν μ r).out f) = M.targetLaw P := by
  have := runLaw_probability ν μ r
  exact (Program.compile_law (hD.sampler_ae hf hR hL r) (M.sample_measurable r)).trans
    (hR.exact hL r)

theorem Implements.query_bound (hD : D.Implements f M P μ ν) (hf : Measurable f)
    (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hr : 1 ≤ r) (hK : M.K ≤ K₀) (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P) :
    (D.policy ν μ r).cost r f ≤ ENNReal.ofReal (costConstant r K₀ z₀) *
      (1 + queryCost ν M.reverseWork r + M.weightedForward P μ r) := by
  have := runLaw_probability ν μ r
  refine (Program.compile_cost (hD.sampler_ae hf hR hL r) (M.queries_measurable r) r hf).trans ?_
  rw [← queryCost_eq _ (M.queries_measurable r) (zero_lt_one.trans_le hr)]
  exact hR.query_bound hL hr hK hz hZ

theorem Implements.query_bound_conditional (hD : D.Implements f M P μ ν)
    (hf : Measurable f) (hR : M.ReverseLaw P μ ν) (hL : M.LogLower P μ)
    (hr : 1 ≤ r) (hK : M.K ≤ K₀) (hz : 0 < z₀) (hZ : z₀ ≤ M.normalizer P)
    {Q : Measure Z} [IsProbabilityMeasure Q] (hQ : P.withDensity (M.scoreMean μ) ≪ Q) :
    (D.policy ν μ r).cost r f ≤ ENNReal.ofReal (costConstant r K₀ z₀) *
      (1 + queryCost ν M.reverseWork r +
        eLpNorm ((P.withDensity (M.scoreMean μ)).rnDeriv Q) 2 Q ^ (1/r) *
          eLpNorm (M.forwardCost μ r) (ENNReal.ofReal (2*r)) Q) := by
  refine (hD.query_bound hf hR hL hr hK hz hZ).trans ?_
  exact mul_le_mul_right (add_le_add le_rfl (hR.conditional_cost (by linarith) hQ)) _

/-- Lemma 9 in the adaptive query model. This is one and the same policy
for every observable oracle for which the displayed primitive hypotheses
hold, with no assumption about allocation, stopping or its ultimate cost. -/
theorem allocation (D : Routines (Space d) Z F R) (ν : Measure R) (μ : Measure F)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hr : 1 ≤ r) :
    ∃ p : Policy d Z, ∀ (f : Space d → ℝ) (M : Operations Z F R)
      (P : Measure Z) [IsProbabilityMeasure P] (K₀ z₀ : ℝ),
      Measurable f → D.Implements f M P μ ν → M.ReverseLaw P μ ν → M.LogLower P μ →
      M.K ≤ K₀ → 0 < z₀ → z₀ ≤ M.normalizer P →
      (∀ᵐ t ∂seedLaw, p.Terminates f t) ∧
      seedLaw.map (p.out f) = M.targetLaw P ∧
      p.cost r f ≤ ENNReal.ofReal (costConstant r K₀ z₀) *
        (1 + queryCost ν M.reverseWork r + M.weightedForward P μ r) := by
  refine ⟨D.policy ν μ r,?_⟩
  intro f M P _ K₀ z₀ hf hD hR hL hK hz hZ
  exact ⟨hD.terminates hf hR hL r,hD.exact hf hR hL r,
    hD.query_bound hf hR hL hr hK hz hZ⟩

end Allocation.Routines

end GaussianTilts
