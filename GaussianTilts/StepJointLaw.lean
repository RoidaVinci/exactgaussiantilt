module

public import GaussianTilts.StepMixture

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace Step
variable {d : ℕ} {n : ℝ} {g : Space d → ℝ}

variable {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

open Allocation
variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure Ω} {η : Measure U} {ν : Measure V}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ν]

namespace Sensor
variable (p : Sensor d Ω)
omit [IsProbabilityMeasure ν]

/-- Joint success measure after the branch label is discarded. The integrand
retains all ordinary pilot slots, the trigger seed and the prospective local
tape on the forward side. The successful reverse output exposes precisely
the state and combined score. There is no conditioning on local success. -/
theorem joint_law {C : ℝ} {M : Operations (Space d) U V}
    (hR : M.ReverseLaw (gaussian d) η ν) (hK : M.K = Local.mass d) (hv : Extra η C n g M.S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ψ : Space d × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, Chain.test ψ (p.reverse n M z) ∂backLaw d μ m η ν n) =
      ∫⁻ t, ENNReal.ofReal (p.score n M.S t.1 t.2 / mass d n) *
        ψ ((t.1 none).1,p.score n M.S t.1 t.2) ∂joint d μ m η := by
  have hr : Measurable (fun z : BackTape d Ω m U V => Chain.test ψ (p.reverse n M z)) :=
    (Chain.test_meas hψ).comp (p.reverse_meas _ _)
  have hψ' : Measurable (fun t : Batch d Ω m × U =>
      ψ ((t.1 none).1,p.score n M.S t.1 t.2)) :=
    hψ.comp ((((measurable_pi_apply none).comp measurable_fst).fst).prodMk
      (p.score_meas hv))
  have hmeas : Measurable (fun t : Batch d Ω m × U =>
      ENNReal.ofReal (p.R t.1) * ψ ((t.1 none).1,p.score n M.S t.1 t.2)) :=
    (p.R_meas.comp measurable_fst).ennreal_ofReal.mul hψ'
  have he := p.local_law (m:=m) hR hv μ hψ
  rw [hK] at he
  rw [back_integral _ hr]
  simp only [reverse, Sum.elim_inl,Sum.elim_inr,weight]
  rw [p.central_law hv μ hψ,he,← lintegral_add_left hmeas,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (mass_pos _ _)).ne')]
  refine lintegral_congr fun t => ?_
  rw [← add_mul,← ENNReal.ofReal_add (p.R_pos _).le (p.activated_nonneg _ M.sPos _),
    ← mul_assoc, ENNReal.ofReal_div_of_pos (mass_pos _ _),div_eq_mul_inv,mul_comm
      (ENNReal.ofReal (mass d n))⁻¹]
  rfl

theorem reverse_law {C : ℝ} {M : Operations (Space d) U V}
    (hR : M.ReverseLaw (gaussian d) η ν) (hK : M.K = Local.mass d) (hv : Extra η C n g M.S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ψ : Space d × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, Chain.test ψ (p.reverse n M z) ∂backLaw d μ m η ν n) =
      ∫⁻ w, ∫⁻ t, ENNReal.ofReal (p.forward n M.S w t / mass d n) *
        ψ (w,p.forward n M.S w t) ∂tapeLaw d μ m η ∂gaussian d := by
  have hm : Measurable (fun t : Batch d Ω m × U =>
      ENNReal.ofReal (p.score n M.S t.1 t.2 / mass d n) *
        ψ ((t.1 none).1,p.score n M.S t.1 t.2)) :=
    ((p.score_meas hv).div_const _).ennreal_ofReal.mul
      (hψ.comp ((((measurable_pi_apply none).comp measurable_fst).fst).prodMk
        (p.score_meas hv)))
  rw [p.joint_law hR hK hv μ hψ,← (join_law d μ m η).lintegral_comp hm]
  exact lintegral_prod _ (hm.comp join_meas).aemeasurable

end Sensor
end Step
end GaussianTilts
