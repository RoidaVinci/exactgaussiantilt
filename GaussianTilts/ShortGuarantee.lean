module

public import GaussianTilts.ShortModel
public import GaussianTilts.ShortCost
public import GaussianTilts.PathLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

namespace ShortStep
open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

variable [IsProbabilityMeasure η] [IsProbabilityMeasure ν]
  (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)
  {B : ℝ} {G g : Space d → Space d → ℝ}

def price (m : ℕ) (n r C B : ℝ) :=
  fee r * (((m:ℝ)+1)*C) + fee r * Real.exp (-Real.sqrt n/(256*r)) * (1+B)

/-- Both work estimates hold at each prefix, including every failure.
For the forward term only the conditional work norm is squared. -/
theorem work_cost (m : ℕ) (hr : 1 ≤ r) (hn : 24 ≤ n) (hB : 0 ≤ B)
    (he : ∀ x, Local.Estimate (M x) η ν (G x) r B)
    (hflag : ∀ x, (∫ z, (Path.sensor H x).flag z ∂Step.law d seedLaw) ≤
      lossRate*Real.exp (-n/64))
    (hl : (model H E m n).Law (gaussian d) (tapeLaw d seedLaw m η)
      (backLaw d seedLaw m η ν n)) :
    (model H E m n).Cost (tapeLaw d seedLaw m η) (backLaw d seedLaw m η ν n) r
      (price m n r C B) := by
  let N := model H E m n
  have h (x : Space d) := costs (N := N.ops x) H E x hr hn (hflag x) hB
    (he x) rfl rfl rfl (rareCost H E m x hr (he x) hB)
  have hC := H.nonneg
  have hp : 0 < fee r := zero_lt_one.trans_le (fee_ge r)
  refine ⟨by unfold price; positivity,fun x => (h x).2,fun x => ?_⟩
  exact ((hl.ops_law x).replay_le hr).trans (h x).1

/-- Quantitative inputs before any allocation constant is chosen. -/
structure Hypotheses (M : Space d → Operations (Space d) U V) (H : Pilot.Execution p f r C)
    (η : Measure U) (ν : Measure V) (G g : Space d → Space d → ℝ) (m : ℕ) (n B : ℝ) : Prop where
  order : 1 ≤ r
  size : (m:ℝ)+1 = n^2
  large : threshold Path.extraBound ≤ n
  budget : 0 ≤ B
  estimate : ∀ x, Local.Estimate (M x) η ν (G x) r B
  mass_eq : ∀ x, (M x).K = Local.mass d
  local_eq : ∀ x w, G x w = Real.sqrt n * g x w
  small : ∀ x, Small n (g x)
  accurate : ∀ x, (Path.sensor H x).accurate seedLaw n (g x)

namespace Hypotheses
variable {H}
variable (h : Hypotheses M H η ν G g m n B)
include h

omit [IsProbabilityMeasure η] [IsProbabilityMeasure ν] in
theorem large24 : 24 ≤ n :=
  (le_max_left (24:ℝ) ((2*(Path.extraBound+3))^2)).trans h.large

omit [IsProbabilityMeasure η] [IsProbabilityMeasure ν] in
theorem extra (x : Space d) : Extra η Path.extraBound n (g x) (M x).S :=
  Path.as_extra (h.estimate x) (h.local_eq x)

omit [IsProbabilityMeasure ν] in
theorem joint :
    (model H E m n).Law (gaussian d) (tapeLaw d seedLaw m η) (backLaw d seedLaw m η ν n) :=
  law H E m n (fun x => (h.estimate x).law) h.mass_eq h.extra

theorem cost :
    (model H E m n).Cost (tapeLaw d seedLaw m η) (backLaw d seedLaw m η ν n) r
      (price m n r C B) :=
  work_cost H E m h.order h.large24 h.budget h.estimate
    (fun x => Sensor.trigger (h.small x) h.large24 (h.accurate x)) (h.joint E)

omit [IsProbabilityMeasure ν] in
theorem log :
    (model H E m n).Log (tapeLaw d seedLaw m η) (fun x w => g x w - logConst/n^2) := by
  intro x
  exact (Step.lemma9 Path.extraBound_pos.le h.large h.size (h.small x) (h.accurate x)
    (h.extra x)).1

end Hypotheses
end ShortStep
end GaussianTilts
