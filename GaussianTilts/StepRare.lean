module

public import GaussianTilts.StepSelect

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

def tested (n : ℝ) (q : Space d × ℝ) (a : Ω × Rest d Ω m) : Result (Space d) := by
  classical
  exact if (q.1,a.1) ∈ p.request then
    .inr (q.1,p.R (completed q.1 a)+kappa n*q.2) else .inl ()

theorem completed_meas :
    Measurable (Function.uncurry (completed (d:=d) (Ω:=Ω) (m:=m))) :=
  attach_meas.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)

theorem tested_meas (n : ℝ) :
    Measurable (Function.uncurry (p.tested (m:=m) n)) := by
  have ht : MeasurableSet {z : (Space d × ℝ) × Ω × Rest d Ω m | (z.1.1,z.2.1) ∈ p.request} :=
    p.request_meas.preimage (measurable_fst.fst.prodMk measurable_snd.fst)
  have hc : Measurable (fun t : (Space d × ℝ) × Ω × Rest d Ω m => completed t.1.1 t.2) :=
    completed_meas.comp (measurable_fst.fst.prodMk measurable_snd)
  exact Measurable.ite ht
    (measurable_inr.comp (measurable_fst.fst.prodMk
      ((p.R_meas.comp hc).add (measurable_const.mul measurable_fst.snd)))) measurable_const

def finish (n : ℝ) (q : Result (Space d)) (a : Ω × Rest d Ω m) :=
  Sum.elim (fun _ => (Sum.inl () : Result (Space d))) (fun v => p.tested n v a) q

theorem finish_meas (n : ℝ) : Measurable (Function.uncurry (p.finish (m:=m) n)) := by
  exact Program.measurable_cases (W := Result (Space d) × Ω × Rest d Ω m)
    (A := Unit) (B := Space d × ℝ) (e := Prod.fst) (l := fun _ => (Sum.inl () : Result (Space d)))
    (r := fun t => p.tested n t.2 t.1.2) measurable_fst measurable_const
    ((p.tested_meas _).comp (measurable_snd.prodMk measurable_fst.snd))

theorem fromLocal_eq (n : ℝ) (M : Operations (Space d) U V) (z : LocalTape d Ω m V) :
    p.fromLocal n M z = p.finish n (M.result z.1) z.2 := by
  classical
  by_cases h : z.1 ∈ M.ok <;>
    simp [fromLocal,finish,tested,Operations.result,Operations.exposed,h,completed]

theorem fromLocal_meas (n : ℝ) (M : Operations (Space d) U V) :
    Measurable (p.fromLocal (m:=m) n M) := by
  rw [show p.fromLocal (m:=m) n M = (fun z => p.finish n (M.result z.1) z.2)
    from funext (p.fromLocal_eq _ _)]
  exact (p.finish_meas _).comp ((M.result_measurable.comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure ν] in
theorem tested_integral (n : ℝ) (M : Operations (Space d) U V)
    (hR : M.ReverseLaw (gaussian d) η ν) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ψ : Space d × ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    (∫⁻ z, Chain.test ψ (p.fromLocal n M z) ∂localLaw d μ m ν) =
      ∫⁻ w, ∫⁻ a, ENNReal.ofReal (M.S w a/M.K) *
        (∫⁻ b, Chain.test ψ (p.tested n (w,M.S w a) b) ∂μ.prod (restLaw d μ m)) ∂η ∂gaussian d := by
  let B := μ.prod (restLaw d μ m)
  let H (y : Space d × ℝ) := ∫⁻ b, Chain.test ψ (p.tested n y b) ∂B
  have hm : Measurable H := ((Chain.test_meas hψ).comp (p.tested_meas n)).lintegral_prod_right'
  have hz : Measurable (fun z : LocalTape d Ω m V => Chain.test ψ (p.fromLocal n M z)) :=
    (Chain.test_meas hψ).comp (p.fromLocal_meas _ _)
  rw [lintegral_prod _ hz.aemeasurable]
  refine Eq.trans ?_ ((Chain.law_iff M).mp hR H hm)
  refine lintegral_congr fun v => ?_
  simp_rw [p.fromLocal_eq]
  cases M.result v with
  | inl _ => simp [finish]
  | inr q => rfl

end Sensor
end Step
end GaussianTilts
