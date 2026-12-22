module

public import GaussianTilts.StepRare
public import GaussianTilts.ChainShuffle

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

abbrev Fill (d : ℕ) (Ω : Type) (m : ℕ) := Ω × Rest d Ω m

def fill (p : (Space d × U) × Fill d Ω m) : Batch d Ω m × U :=
  (Sensor.completed p.1.1 p.2,p.1.2)

theorem fill_law (d : ℕ) (μ : Measure Ω) (m : ℕ) (η : Measure U)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    MeasurePreserving fill (((gaussian d).prod η).prod (μ.prod (restLaw d μ m)))
      (joint d μ m η) := by
  have h₁ := Chain.shuffle_law (gaussian d) η μ (restLaw d μ m)
  have h₂ := (MeasurePreserving.id (law d μ)).prod
    (Measure.measurePreserving_swap (μ := η) (ν := restLaw d μ m))
  have h₃ := (measurePreserving_prodAssoc (law d μ) (restLaw d μ m) η).symm
  exact ((attach_law d μ m).prod (MeasurePreserving.id η)).comp (h₃.comp (h₂.comp h₁))

namespace Sensor
variable (p : Sensor d Ω)

def activated (n : ℝ) (S : Space d → U → ℝ) (t : Batch d Ω m × U) :=
  kappa n * p.flag (t.1 none) * S (t.1 none).1 t.2

theorem activated_meas (n : ℝ) {S : Space d → U → ℝ}
    (hS : Measurable (Function.uncurry S)) :
    Measurable (p.activated (m:=m) n S) :=
  (measurable_const.mul (p.flag_meas.comp ((measurable_pi_apply none).comp
      measurable_fst))).mul (hS.comp ((((measurable_pi_apply none).comp
      measurable_fst).fst).prodMk measurable_snd))

omit [MeasurableSpace U] in
theorem activated_nonneg (n : ℝ) {S : Space d → U → ℝ}
    (hs : ∀ x u, 0 < S x u) (t : Batch d Ω m × U) : 0 ≤ p.activated n S t :=
  mul_nonneg (mul_nonneg (kappa_pos _).le (p.flag_nonneg _)) (hs _ _).le

theorem local_point (n : ℝ) (M : Operations (Space d) U V) (ψ : Space d × ℝ → ℝ≥0∞)
    (w : Space d) (u : U) (a : Fill d Ω m) :
    ENNReal.ofReal (kappa n*M.K) *
      (ENNReal.ofReal (M.S w u/M.K) * Chain.test ψ (p.tested n (w,M.S w u) a)) =
    ENNReal.ofReal (p.activated n M.S (fill ((w,u),a))) *
      ψ (w,p.score n M.S (completed w a) u) := by
  classical
  by_cases ha : (w,a.1) ∈ p.request
  · have hk : 0 ≤ kappa n * M.K := mul_nonneg (kappa_pos _).le M.kPos.le
    simp only [tested, ha, ite_true, Chain.test_right, activated,fill,completed,
      score,attach_first,flag,Set.indicator_of_mem ha,mul_one]
    rw [← mul_assoc,← ENNReal.ofReal_mul hk,mul_assoc,mul_div_cancel₀ _ M.kPos.ne']
  · simp [tested,ha,activated,fill,completed,flag]

/- Fill every remaining pilot slot after local success, then apply the
threshold test once. Failure in either place carries zero test mass. -/
omit [IsProbabilityMeasure ν] in
theorem local_law {C : ℝ} {M : Operations (Space d) U V}
    (hR : M.ReverseLaw (gaussian d) η ν) (hv : Extra η C n g M.S)
    (μ : Measure Ω) [IsProbabilityMeasure μ] {ψ : Space d × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ENNReal.ofReal (kappa n*M.K) *
      (∫⁻ z, Chain.test ψ (p.fromLocal n M z) ∂localLaw d μ m ν) =
      ∫⁻ t, ENNReal.ofReal (p.activated n M.S t) *
        ψ ((t.1 none).1,p.score n M.S t.1 t.2) ∂joint d μ m η := by
  let H (t : Batch d Ω m × U) := ENNReal.ofReal (p.activated n M.S t) *
    ψ ((t.1 none).1,p.score n M.S t.1 t.2)
  have hm : Measurable H :=
    (p.activated_meas n M.measurableS).ennreal_ofReal.mul
      (hψ.comp ((((measurable_pi_apply none).comp measurable_fst).fst).prodMk
        (p.score_meas hv)))
  have hf := fill_law d μ m η
  have hh : Measurable (fun t : (Space d × U) × Fill d Ω m => H (fill t)) :=
    hm.comp hf.measurable
  have hi : Measurable (fun y : Space d × U =>
      ∫⁻ a, H (fill (y,a)) ∂μ.prod (restLaw d μ m)) := hh.lintegral_prod_right'
  change _ = ∫⁻ t, H t ∂joint d μ m η
  rw [p.tested_integral _ _ hR μ hψ, ← hf.lintegral_comp hm,
    lintegral_prod _ hh.aemeasurable, lintegral_prod _ hi.aemeasurable]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun w => lintegral_congr fun u => lintegral_congr fun a =>
    p.local_point n M ψ w u a

end Sensor
end Step
end GaussianTilts
