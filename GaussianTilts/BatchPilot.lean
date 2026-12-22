module

public import GaussianTilts.PathPilot
public import GaussianTilts.StepSelect
public import GaussianTilts.ChainShuffle
public import GaussianTilts.ProgramFinite

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.ShortStep

/-! Run a full batch of pilots, at every proposed increment. The same code
and bounds apply when the distinguished increment has already been fixed. -/

open Step Pilot
open Allocation (queryCost Operations)
open GaussianTilts.Path (sensor)

variable {d m : ℕ} {r C : ℝ} {f : Space d → ℝ}
  {p : Randomized d (Space d × Space d) ℝ}

def slotInput (i : Index m) (z : Space d × Batch d ℝ m) := ((z.1,(z.2 i).1),(z.2 i).2)

theorem slotInput_m (d : ℕ) (i : Index m) : Measurable (slotInput (d:=d) i) := by
  have ht : Measurable (fun z : Space d × Batch d ℝ m => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (measurable_fst.prodMk ht.fst).prodMk ht.snd

def pilots (p : Randomized d (Space d × Space d) ℝ) (m : ℕ) :
    Program (Space d) (Space d × Batch d ℝ m) (Values m) :=
  Program.collect (fun i => p.pre (slotInput i) (slotInput_m d i))

variable (H : Execution p f r C)

def work (x : Space d) (t : Batch d ℝ m) := ∑ i, H.cost (slotInput i (x,t))

def ready (m : ℕ) : Set (Space d × Batch d ℝ m) :=
  {z | ∀ i, slotInput i z ∈ H.ready}

theorem work_m (m : ℕ) : Measurable (Function.uncurry (work (m:=m) H)) :=
  Finset.measurable_fun_sum Finset.univ (fun (i : Index m) _ => H.cost_m.comp (slotInput_m d i))

theorem ready_m (m : ℕ) : MeasurableSet (ready H m) := by
  simp only [ready,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => H.ready_m.preimage (slotInput_m d i)

theorem runs_exact (x : Space d) (t : Batch d ℝ m) (h : (x,t) ∈ ready H m) :
    (pilots p m).Runs f (x,t) (values (sensor H x) t) (work H x t) :=
  Program.runs_collect (p := fun i => p.pre (slotInput i) (slotInput_m d i))
    (w := fun i => H.cost (slotInput i (x,t))) (fun i => H.runs _ (h i))

theorem runs (x : Space d) (t : Batch d ℝ m) (h : (x,t) ∈ ready H m) :
    (pilots p m).RunsLE f (x,t) (values (sensor H x) t) (work H x t) :=
  (runs_exact H x t h).le

theorem slot_ready (x : Space d) :
    ∀ᵐ z ∂law d seedLaw, ((x,z.1),z.2) ∈ H.ready := by
  have h : MeasurableSet {z : Slot d ℝ | ((x,z.1),z.2) ∈ H.ready} :=
    H.ready_m.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  exact (Measure.ae_prod_iff_ae_ae h).mpr (Eventually.of_forall fun w => H.ae_ready (x,w))

theorem ready_all (m : ℕ) (x : Space d) :
    ∀ᵐ t ∂batchLaw d seedLaw m, (x,t) ∈ ready H m := by
  change ∀ᵐ t ∂batchLaw d seedLaw m, ∀ i, slotInput i (x,t) ∈ H.ready
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Index m => law d seedLaw) i).quasiMeasurePreserving.ae
      (slot_ready H x)

theorem ready_fill (m : ℕ) (x w : Space d) :
    ∀ᵐ t ∂seedLaw.prod (restLaw d seedLaw m), (x,Sensor.completed w t) ∈ ready H m := by
  change ∀ᵐ t ∂seedLaw.prod (restLaw d seedLaw m),
    ∀ i, slotInput i (x,Sensor.completed w t) ∈ H.ready
  refine ae_all_iff.mpr fun i => ?_
  cases i with
  | none =>
    have hd : MeasurePreserving Prod.fst (seedLaw.prod (restLaw d seedLaw m)) seedLaw :=
      measurePreserving_fst
    exact hd.quasiMeasurePreserving.ae (H.ae_ready (x,w))
  | some i =>
    have hd : MeasurePreserving (fun z => z.2 i) (seedLaw.prod (restLaw d seedLaw m))
        (law d seedLaw) :=
      (measurePreserving_eval (fun _ : Fin m => law d seedLaw) i).comp measurePreserving_snd
    exact hd.quasiMeasurePreserving.ae (slot_ready H x)

theorem slot_cost_m (x : Space d) :
    Measurable (fun z : Slot d ℝ => H.cost ((x,z.1),z.2)) :=
  H.cost_m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem slot_cost (x : Space d) (hr : 1 ≤ r) :
    queryCost (law d seedLaw) (fun z => H.cost ((x,z.1),z.2)) r ≤ ENNReal.ofReal C :=
  Chain.conditional_cost (slot_cost_m H x) (by linarith) (fun w => H.bound (x,w))

private theorem work_bound {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (m : ℕ)
    (x : Space d) {b : Y → Batch d ℝ m} (hb : Measurable b) (hr : 1 ≤ r)
    (h : ∀ i, queryCost μ (fun y => H.cost (slotInput i (x,b y))) r ≤ ENNReal.ofReal C) :
    queryCost μ (fun y => work H x (b y)) r ≤ ENNReal.ofReal (((m:ℝ)+1)*C) := by
  let c := fun i : Index m => fun y => H.cost (slotInput i (x,b y))
  have hm (i : Index m) : Measurable (c i) :=
    H.cost_m.comp ((slotInput_m d i).comp (measurable_const.prodMk hb))
  have hq : queryCost μ (fun y => work H x (b y)) r ≤ ∑ i, queryCost μ (c i) r :=
    Allocation.queryCost_sum μ hm hr
  refine hq.trans ((Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => H.nonneg)]
  simp [Index]

theorem work_all (m : ℕ) (x : Space d) (hr : 1 ≤ r) :
    queryCost (batchLaw d seedLaw m) (work H x) r ≤ ENNReal.ofReal (((m:ℝ)+1)*C) := by
  refine work_bound H _ m x measurable_id hr fun i => ?_
  exact (Allocation.queryCost_comp
    (measurePreserving_eval (fun _ : Index m => law d seedLaw) i) (slot_cost_m H x) r).trans_le
      (slot_cost H x hr)

theorem work_fill (m : ℕ) (x w : Space d) (hr : 1 ≤ r) :
    queryCost (seedLaw.prod (restLaw d seedLaw m))
      (fun t => work H x (Sensor.completed w t)) r ≤ ENNReal.ofReal (((m:ℝ)+1)*C) := by
  have hm : Measurable (Sensor.completed w (m:=m) (Ω:=ℝ)) :=
    attach_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  refine work_bound H _ m x hm hr fun i => ?_
  cases i with
  | none =>
    have hd : MeasurePreserving Prod.fst (seedLaw.prod (restLaw d seedLaw m)) seedLaw :=
      measurePreserving_fst
    exact (Allocation.queryCost_comp hd (H.charge_m (x,w)) r).trans_le (H.bound (x,w))
  | some i =>
    have hd : MeasurePreserving (fun z => z.2 i) (seedLaw.prod (restLaw d seedLaw m))
        (law d seedLaw) :=
      (measurePreserving_eval (fun _ : Fin m => law d seedLaw) i).comp measurePreserving_snd
    exact (Allocation.queryCost_comp hd (slot_cost_m H x) r).trans_le (slot_cost H x hr)

end GaussianTilts.ShortStep
