module

public import GaussianTilts.Statements
public import GaussianTilts.PaperAllocationProofBridge
public import GaussianTilts.AllocationExtraConditional

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper

open Allocation
open scoped Program

namespace AllocationBridge

variable {X U V : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V]
  (M : Operations X U V) (P : Measure X) (μ : Measure U)

theorem target_eq (hT : Integrable M.T P) (hZ : 0 < M.normalizer P)
    (E : Set X) (hE : MeasurableSet E) :
    (M.targetLaw P).real E = (∫ x in E, M.T x ∂P) / M.normalizer P := by
  have hnn : 0 ≤ᵐ[P.restrict E] (fun x => M.T x / M.normalizer P) :=
    Eventually.of_forall fun x => (div_pos (M.tPos x) hZ).le
  rw [measureReal_def,Operations.targetLaw,withDensity_apply _ hE,
    ← ofReal_integral_eq_lintegral_ofReal (hT.div_const _).integrableOn hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn),integral_div]

theorem weighted_eq {r : ℝ} (hr : 0 < r) :
    (∫⁻ x, M.scoreMean μ x * work μ (M.forwardWork x) r ^ r ∂P) ^ (1/r) =
      M.weightedForward P μ r := by
  simp only [Operations.weightedForward,work,one_div,ENNReal.rpow_inv_rpow hr.ne']
  rfl

theorem cost_eq {r : ℝ} (hr : 0 < r) :
    (fun x => work μ (M.forwardWork x) r) = M.forwardCost μ r :=
  funext fun x => (Allocation.queryCost_moment μ (M.forwardWork x) hr).symm

end AllocationBridge

open AllocationBridge

/-- Exact allocation with a uniform scalar-query algorithm. -/
theorem lemma4 : AllocationClaim := by
  classical
  intro r K₀ z₀ hr hK₀ hz
  have hr' : 0 < r := zero_lt_one.trans_le hr
  refine ⟨costConstant r K₀ z₀,costConstant_pos hr (zero_lt_one.trans_le hK₀) hz,?_⟩
  intro Q X U V _ _ _ _ _ _ _ μ ν _ _ target forward reverse
  let D : Routines Q X U V := ⟨forward.toProgram,reverse.toProgram,target.toProgram⟩
  have := runLaw_probability ν μ r
  refine ⟨algorithm (D.sampler r) (runLaw ν μ r),?_⟩
  intro f P _ T S K ok v a b hf ht htp hs hsp hk hK ho hv hvp ha hb
    htRun hfRun hrRun hrev hlog hZ
  let M : Operations X U V := {
    T := T, S := S, K := K, ok := ok
    state := fun t => (v t).1
    score := fun t => (v t).2
    forwardWork := a, reverseWork := b
    kLower := hk, tPos := htp, sPos := hsp, scorePos := hvp
    measurableT := ht, measurableS := hs, measurableOK := ho
    measurableState := hv.fst, measurableScore := hv.snd
    measurableForwardWork := ha, measurableReverseWork := hb }
  have hR : M.ReverseLaw P μ ν := hrev
  have hL : M.LogLower P μ := hlog
  have hD : D.Implements f M P μ ν := {
    forward := hfRun.mono fun _ h => h.mono fun _ hu => Routine.toProgram_runsLE hu
    reverse := hrRun.mono fun _ hw => Routine.toProgram_runsLE hw
    target := htRun.mono fun _ hx => Routine.toProgram_runsLE hx }
  have hT := hR.target_integrable hL (order_pos r)
  refine ⟨hT,?_,?_⟩
  · refine solves hr' hf (M.sample_measurable r) (M.queries_measurable r)
      (hD.sampler_ae hf hR hL r) ?_ ?_
    · intro E hE
      rw [hR.exact hL r]
      exact target_eq M P hT (hz.trans_le hZ) E hE
    · have h := hR.query_bound hL hr hK hz hZ
      rw [queryCost_moment ν _ hr',← weighted_eq M P μ hr'] at h
      exact h
  · intro D' _ hD'
    have h := hR.conditional_cost_sigmaFinite hr' hD'
    rw [← weighted_eq M P μ hr',← cost_eq M μ hr'] at h
    exact h

end GaussianTilts.Paper
