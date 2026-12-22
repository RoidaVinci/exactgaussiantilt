module

public import GaussianTilts.PathAvailable

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Path
variable {d : ℕ} {B ξ r s t a L C : ℝ}

/-- One short or terminal record with the Gaussian state and the translated
conditional log-likelihood supplies an interval in the path construction. -/
theorem Segment.available {h n : ℝ} (H : Segment B s h n)
    {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    [StandardBorelSpace U] [StandardBorelSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Chain.Code (Space d) (Space d) (Space d) U V)
    (hs : ∀ f, IsObserved B ξ f → ∃ M : Chain.Model (Space d) (Space d) U V,
      Nonempty (Chain.Execution D f M μ ν) ∧ M.Law (gaussian d) μ ν ∧
      M.K ≤ Real.exp L ∧ M.Log μ (fun x z => g f B s h x z - L) ∧ M.Cost μ ν r C) :
    Available d B ξ r s (s+h) L C :=
  ⟨Space d,U,V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,gaussian d,μ,ν,inferInstance,inferInstance,
    inferInstance,Function.uncurry (move B h),D,move_m _ _ measurable_fst measurable_snd,
    H.gaussianMove d,hs⟩

/-- Full path projection at the origin. The endpoint of the reference path is
standard Gaussian. The law of its increments stays in the allocated state,
so no conditional distribution of a bridge needs to be computed by a policy. -/
theorem Available.full (hB : 0 < B) (hr : 1 ≤ r) (h : Available d B ξ r 0 B L C) :
    Full d B ξ r L C := by
  obtain ⟨Z,U,V,mZ,mU,mV,iZ,bZ,bU,bV,P,μ,ν,pP,pμ,pν,e,D,he,hg,h⟩ := h
  let E : ScoreRoutines (Space d) Z U V :=
    ⟨D.forward.pre (fun t => (0,t)) (measurable_const.prodMk measurable_id),
     D.reverse.pre (fun v => (0,v)) (measurable_const.prodMk measurable_id)⟩
  refine ⟨Z,U,V,mZ,mU,mV,iZ,bZ,bU,bV,P,μ,ν,pP,pμ,pν,fun z => e (0,z),E,
    hg.endpoint hB he,fun f hf => ?_⟩
  obtain ⟨M,⟨u⟩,hrv,hk,hl,hc⟩ := h f hf
  have hE : E.Exec f (M.ops 0) P μ ν := by
    refine ⟨Eventually.of_forall fun z => (u.aeF 0 z).mono fun t ht => u.runF _ ht,
      (u.aeR 0).mono fun v hv => ?_⟩
    rw [M.ops_result]
    exact u.runR _ hv
  refine ⟨M.ops 0,hE,hrv.ops_law 0,hk,?_,hc.rev 0,?_⟩
  · intro z
    have ht := hl 0 z
    rw [increment,F_final f hB,F_zero] at ht
    exact ht
  · exact (hc.weighted hr hrv 0).trans (ENNReal.ofReal_mono
      (mul_le_mul_of_nonneg_right hk hc.nonneg))

end Path
end GaussianTilts
