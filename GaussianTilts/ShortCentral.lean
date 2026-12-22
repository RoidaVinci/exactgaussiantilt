module

public import GaussianTilts.ShortForward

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

abbrev CenInput (d m : ℕ) (U : Type) := Space d × CentralTape d ℝ m U

def reorder (i : Index m) (a : Values m) : Values m := a ∘ Equiv.swap none i

theorem reorder_m {X : Type} [MeasurableSpace X] {i : X → Index m} {a : X → Values m}
    (hi : Measurable i) (ha : Measurable a) : Measurable fun x => reorder (i x) (a x) := by
  have hm : Measurable (fun z : Values m × Index m => reorder z.2 z.1) :=
    measurable_from_prod_countable_left fun j => Measurable.of_eval fun k =>
      measurable_pi_apply (Equiv.swap none j k)
  exact hm.comp (ha.prodMk hi)

def cenBatch (z : CenInput d m U) := (z.1,z.2.1.1)

theorem cenBatch_m : Measurable (cenBatch (d:=d) (m:=m) (U:=U)) :=
  measurable_fst.prodMk measurable_snd.fst.fst

def cenPacket (a : CenInput d m U × Values m) : Input d m U :=
  let i := pick a.2 a.1.2.1.2
  (a.1.1,swap i a.1.2.1.1 none,a.1.2.2,reorder i a.2)

theorem cenPacket_m : Measurable (cenPacket (d:=d) (m:=m) (U:=U)) := by
  have hi : Measurable (fun a : CenInput d m U × Values m => pick a.2 a.1.2.1.2) :=
    pick_meas.comp (measurable_snd.prodMk measurable_fst.snd.fst.snd)
  have ht : Measurable (fun a : CenInput d m U × Values m =>
      swap (pick a.2 a.1.2.1.2) a.1.2.1.1 none) :=
    (measurable_pi_apply none).comp (swap_joint hi measurable_fst.snd.fst.fst)
  exact measurable_fst.fst.prodMk (ht.prodMk (measurable_fst.snd.snd.prodMk
    (reorder_m hi measurable_snd)))

def centralProgram (p : Pilot.Randomized d (Space d × Space d) ℝ)
    (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Program (Space d) (CenInput d m U) (Result (Space d)) :=
  ((pilots p m).pre _ cenBatch_m).bind
    (((assess D m n).pre _ cenPacket_m).post Sum.inr measurable_inr)

variable (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)

def cenReady (m : ℕ) : Set (CenInput d m U) :=
  {a | cenBatch a ∈ ready H m ∧
    (a.1,((Path.sensor H a.1).selected a.2.1 none).1,a.2.2) ∈ E.forwardReady}

theorem cenReady_m (m : ℕ) : MeasurableSet (cenReady H E m) := by
  have hm : Measurable (fun z : CenInput d m U => (Path.sensor H z.1).selected z.2.1 none) :=
    (measurable_pi_apply none).comp ((selected_joint_m H m).comp
      (measurable_fst.prodMk measurable_snd.fst))
  exact ((ready_m H m).preimage cenBatch_m).inter
    (E.measurableForwardReady.preimage (measurable_fst.prodMk (hm.fst.prodMk measurable_snd.snd)))

theorem cenFull [IsProbabilityMeasure η] (m : ℕ) (x : Space d) :
    ∀ᵐ t ∂centralLaw d seedLaw m η, (x,t) ∈ cenReady H E m := by
  have hm : MeasurableSet {t | (x,t) ∈ cenReady H E m} :=
    (cenReady_m H E m).preimage (measurable_const.prodMk measurable_id)
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  have h₁ : ∀ᵐ t ∂pickLaw d seedLaw m, (x,t.1) ∈ ready H m :=
    measurePreserving_fst.quasiMeasurePreserving.ae (ready_all H m x)
  filter_upwards [h₁] with t ht
  exact (E.forwardFull x ((Path.sensor H x).selected t none).1).mono fun u hu => ⟨ht,hu⟩

theorem cenCharge (x : Space d) (t : CentralTape d ℝ m U) :
    optionalWork H M x ((Path.sensor H x).selected t.1) t.2 =
      (Path.sensor H x).centralTriggered (M x) t := by
  by_cases h : (Path.sensor H x).selected t.1 none ∈ (Path.sensor H x).request <;>
    simp [optionalWork,Sensor.centralTriggered,h]

theorem centralRuns (n : ℝ) (x : Space d) (t : CentralTape d ℝ m U)
    (h : (x,t) ∈ cenReady H E m) :
    (centralProgram p D m n).RunsLE f (x,t) ((Path.sensor H x).fromCentral n (M x).S t)
      (centralWork H M x t) := by
  have h₁ := Program.RunsLE.pre (w := (x,t)) cenBatch_m (runs H x t.1.1 h.1)
  have h₂ := assess_runs H E n x ((Path.sensor H x).selected t.1) t.2 h.2
  have h₃ := (Program.RunsLE.pre (w := ((x,t),values (Path.sensor H x) t.1.1)) cenPacket_m h₂).post
    (measurable_inr (α:=Unit))
  rw [centralWork,← cenCharge]
  exact h₁.bind h₃

include E in
theorem central_measurable (m : ℕ) (n : ℝ) :
    Measurable (fun z : CenInput d m U => (Path.sensor H z.1).fromCentral n (M z.1).S z.2) := by
  have hm : Measurable (fun z : CenInput d m U => (Path.sensor H z.1).selected z.2.1) :=
    (selected_joint_m H m).comp (measurable_fst.prodMk measurable_snd.fst)
  exact measurable_inr.comp ((((measurable_pi_apply none).comp hm).fst).prodMk
    ((score_meas H E m n).comp (measurable_fst.prodMk (hm.prodMk measurable_snd.snd))))

def centralRun [IsProbabilityMeasure η] (m : ℕ) (n : ℝ) :
    Run (centralProgram p D m n) f (centralLaw d seedLaw m η)
      (fun x => (Path.sensor H x).fromCentral n (M x).S) (centralWork H M) :=
  ⟨central_measurable H E m n,centralWork_m H E,cenReady H E m,
    cenReady_m H E m,cenFull H E m,centralRuns H E n⟩

end ShortStep
end GaussianTilts
