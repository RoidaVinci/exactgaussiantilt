module

public import GaussianTilts.ChainModel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

open Allocation
namespace Chain
variable {A X Z F R : Type} [MeasurableSpace A] [MeasurableSpace X]
  [MeasurableSpace Z] [MeasurableSpace F] [MeasurableSpace R]
  {P : Measure Z} {μ : Measure F} {ν : Measure R} {r : ℝ}

theorem test_result (M : Operations Z F R) (ψ : Z × ℝ → ℝ≥0∞) (w : R) :
    test ψ (M.result w) = M.ok.indicator (ψ ∘ M.exposed) w := by
  by_cases h : w ∈ M.ok
  · rw [Operations.result, ite_eq_left h, Set.indicator_of_mem h]
    rfl
  · rw [Operations.result,ite_eq_right h, Set.indicator_of_notMem h]
    rfl

theorem law_iff (M : Operations Z F R) [SFinite μ] :
    M.ReverseLaw P μ ν ↔ ∀ (ψ : Z × ℝ → ℝ≥0∞), Measurable ψ →
    (∫⁻ v, test ψ (M.result v) ∂ν) =
      ∫⁻ z, ∫⁻ u, ENNReal.ofReal (M.S z u / M.K) * ψ (z,M.S z u) ∂μ ∂P := by
  have he (ψ : Z × ℝ → ℝ≥0∞) (hm : Measurable ψ) :
      (∫⁻ p, ψ p ∂(ν.restrict M.ok).map M.exposed) = ∫⁻ v, test ψ (M.result v) ∂ν := by
    rw [lintegral_map hm M.measurableExposed]
    simp_rw [test_result,lintegral_indicator M.measurableOK]
    rfl
  have ht (ψ : Z × ℝ → ℝ≥0∞) (hm : Measurable ψ) :
      (∫⁻ p, ψ p ∂((P.prod μ).withDensity M.density).map M.forwardPair) =
      ∫⁻ z, ∫⁻ u, ENNReal.ofReal (M.S z u / M.K) * ψ (z,M.S z u) ∂μ ∂P := by
    have hm' : Measurable (fun p => ψ (M.forwardPair p)) := hm.comp M.measurablePair
    rw [lintegral_map hm M.measurablePair,lintegral_withDensity_eq_lintegral_mul _
      M.measurableDensity hm']
    have hi : Measurable (fun p => M.density p * ψ (M.forwardPair p)) :=
      M.measurableDensity.mul hm'
    exact lintegral_prod _ hi.aemeasurable
  constructor
  · intro h ψ hm
    rw [← he ψ hm,← ht ψ hm,show _ = _ from h]
  · intro h
    exact Measure.ext_of_lintegral _ (fun ψ hm => (he ψ hm).trans ((h ψ hm).trans (ht ψ hm).symm))

namespace Model
variable {M : Model X Z F R} [Inhabited Z]

theorem law_iff_ops [SFinite μ] : M.Law P μ ν ↔ ∀ x, (M.ops x).ReverseLaw P μ ν := by
  simp only [law_iff,ops_result]
  rfl

theorem Law.ops_law [SFinite μ] (h : M.Law P μ ν) (x : X) :
    (M.ops x).ReverseLaw P μ ν := law_iff_ops.mp h x

/-- A fresh replay at a reverse-proposed state is charged only on success. -/
def replay (M : Model X Z F R) (x : X) := (M.ops x).replayWork

theorem replay_meas (M : Model X Z F R) :
    Measurable (fun a : X × R × F => M.replay a.1 a.2) := by
  let out : X × R × F → Result Z := fun a => M.result (a.1,a.2.1)
  have ho : Measurable out := M.mr.comp (measurable_fst.prodMk measurable_snd.fst)
  have hw : Measurable (fun a : X × R × F => M.fw (a.1,fst (out a),a.2.2)) :=
    M.mf.comp (measurable_fst.prodMk ((fst_meas.comp ho).prodMk measurable_snd.snd))
  have hm := hw.indicator (success_meas.preimage ho)
  convert hm using 1
  funext a
  by_cases h : out a ∈ success
  · exact ((M.ops a.1).replayWork_ok h a.2.2).trans
      (Set.indicator_of_mem (show a ∈ out ⁻¹' success from h) (fun a => M.fw (a.1,fst (out a),a.2.2))).symm
  · exact ((M.ops a.1).replayWork_fail h a.2.2).trans
      (Set.indicator_of_notMem (show a ∉ out ⁻¹' success from h) _).symm

theorem replay_ok (M : Model X Z F R) {x : X} {v : R} (h : M.output x v ∈ success) (t : F) :
    M.replay x (v,t) = M.forwardWork x (fst (M.output x v)) t :=
  (M.ops x).replayWork_ok h _

theorem replay_fail (M : Model X Z F R) {x : X} {v : R} (h : M.output x v ∉ success) (t : F) :
    M.replay x (v,t) = 0 := (M.ops x).replayWork_fail h _

structure Cost (M : Model X Z F R) (μ : Measure F) (ν : Measure R) (r D : ℝ) : Prop where
  nonneg : 0 ≤ D
  rev : ∀ x, queryCost ν (M.reverseWork x) r ≤ ENNReal.ofReal D
  fwd : ∀ x, queryCost (ν.prod μ) (M.replay x) r ≤ ENNReal.ofReal D

theorem Cost.mono {C D : ℝ} (h : M.Cost μ ν r C) (hle : C ≤ D) : M.Cost μ ν r D :=
  ⟨h.nonneg.trans hle,fun x => (h.rev x).trans (ENNReal.ofReal_mono hle),
    fun x => (h.fwd x).trans (ENNReal.ofReal_mono hle)⟩

theorem Cost.weighted [IsProbabilityMeasure μ] {D : ℝ} (h : M.Cost μ ν r D)
    (hr : 1 ≤ r) (hl : M.Law P μ ν) (x : X) :
    (M.ops x).weightedForward P μ r ≤ ENNReal.ofReal (M.K * D) := by
  rw [ENNReal.ofReal_mul M.kPos.le]
  exact ((hl.ops_law x).weighted_le hr).trans (mul_le_mul_right (h.fwd x) _)

end Model
end Chain
end GaussianTilts
