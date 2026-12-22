module

public import GaussianTilts.StepChoice
public import GaussianTilts.ChainIdentity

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

abbrev PickTape (d : ℕ) (Ω : Type) (m : ℕ) := Batch d Ω m × unitInterval
abbrev CentralTape (d : ℕ) (Ω : Type) (m : ℕ) (U : Type) := PickTape d Ω m × U
abbrev LocalTape (d : ℕ) (Ω : Type) (m : ℕ) (V : Type) := V × Ω × Rest d Ω m
abbrev BackTape (d : ℕ) (Ω : Type) (m : ℕ) (U V : Type) :=
  CentralTape d Ω m U ⊕ LocalTape d Ω m V

abbrev pickLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) :=
  (batchLaw d μ m).prod (volume : Measure unitInterval)
abbrev centralLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) (η : Measure U) :=
  (pickLaw d μ m).prod η
abbrev localLaw (d : ℕ) (μ : Measure Ω) (m : ℕ) (ν : Measure V) :=
  ν.prod (μ.prod (restLaw d μ m))

namespace Sensor
variable (p : Sensor d Ω)

def selected (t : PickTape d Ω m) := swap (pick (values p t.1) t.2) t.1

theorem selected_meas : Measurable (p.selected (m:=m)) :=
  swap_joint (pick_meas.comp (((values_meas p).comp measurable_fst).prodMk
    measurable_snd)) measurable_fst

theorem selected_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ψ : Batch d Ω m → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, ψ (p.selected z) ∂pickLaw d μ m) =
      ∫⁻ t, ENNReal.ofReal (p.R t) * ψ t ∂batchLaw d μ m := by
  have hm : Measurable (fun z => ψ (p.selected z)) := hψ.comp p.selected_meas
  rw [lintegral_prod _ hm.aemeasurable,← p.exchange μ hψ]
  exact lintegral_congr fun t => pick_law (values p t) (fun i => ψ (swap i t))

theorem selected_joint (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ψ : Batch d Ω m × U → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, ψ (p.selected z.1,z.2) ∂centralLaw d μ m η) =
      ∫⁻ a, ENNReal.ofReal (p.R a.1) * ψ a ∂joint d μ m η := by
  have hl : Measurable (fun z : CentralTape d Ω m U => ψ (p.selected z.1,z.2)) :=
    hψ.comp ((p.selected_meas.comp measurable_fst).prodMk measurable_snd)
  have hr : Measurable (fun a => ENNReal.ofReal (p.R a.1) * ψ a) :=
    (p.R_meas.comp measurable_fst).ennreal_ofReal.mul hψ
  rw [lintegral_prod _ hl.aemeasurable,lintegral_prod _ hr.aemeasurable,
    p.selected_law μ (ψ := fun t => ∫⁻ u, ψ (t,u) ∂η) hψ.lintegral_prod_right']
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

def fromCentral (n : ℝ) (S : Space d → U → ℝ) (a : CentralTape d Ω m U) :
    Result (Space d) :=
  .inr (((p.selected a.1) none).1, p.score n S (p.selected a.1) a.2)

def completed (w : Space d) (a : Ω × Rest d Ω m) := attach (w,a.1) a.2

def fromLocal (n : ℝ) (M : Operations (Space d) U V) (z : LocalTape d Ω m V) :
    Result (Space d) := by
  classical
  let w := M.state z.1
  let a := completed w z.2
  exact if z.1 ∈ M.ok ∧ a none ∈ p.request then
    .inr (w, p.R a + kappa n * M.score z.1) else .inl ()

theorem central_law {C : ℝ} {S : Space d → U → ℝ} (hv : Extra η C n g S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ψ : Space d × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, Chain.test ψ (p.fromCentral n S z) ∂centralLaw d μ m η) =
      ∫⁻ a, ENNReal.ofReal (p.R a.1) *
        ψ ((a.1 none).1,p.score n S a.1 a.2) ∂joint d μ m η := by
  have hm : Measurable (fun a : Batch d Ω m × U =>
      ψ ((a.1 none).1,p.score n S a.1 a.2)) :=
    hψ.comp ((((measurable_pi_apply none).comp measurable_fst).fst).prodMk
      (p.score_meas hv))
  exact p.selected_joint μ hm

end Sensor
end Step
end GaussianTilts
