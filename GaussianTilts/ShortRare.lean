module

public import GaussianTilts.ShortRareProgram

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.ShortStep

/-! Almost-sure execution for every prefix and unconditional work of
the local branch. The fill estimate is uniform in the point reported
by the reverse program, including the default used on failure. -/

open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r B C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

variable (H : Pilot.Execution p f r C) (E : Local.Execution D f M η ν)

def rareReady (m : ℕ) : Set (RareInput d m V) :=
  {z | (z.1,z.2.1) ∈ E.reverseReady ∧ rareBatch (rareAttach M z) ∈ ready H m}

theorem rareReady_m (m : ℕ) : MeasurableSet (rareReady H E m) :=
  (E.measurableReverseReady.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    ((ready_m H m).preimage (rareBatch_m.comp (rareAttach_m E m)))

theorem rareFull (m : ℕ) (x : Space d) :
    ∀ᵐ t ∂localLaw d seedLaw m ν, (x,t) ∈ rareReady H E m := by
  have hm : MeasurableSet {t : LocalTape d ℝ m V | (x,t) ∈ rareReady H E m} :=
    (rareReady_m H E m).preimage (measurable_const.prodMk measurable_id)
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  filter_upwards [E.reverseFull x] with v hv
  filter_upwards [ready_fill H m x (Chain.fst ((M x).result v))] with t ht
  exact ⟨hv,ht⟩

theorem rareRuns (n : ℝ) (x : Space d) (t : LocalTape d ℝ m V)
    (h : (x,t) ∈ rareReady H E m) :
    (rare p D m n).RunsLE f (x,t) ((Path.sensor H x).fromLocal n (M x) t)
      (rareWork H M x t) := by
  have hr := Program.RunsLE.pre (w := (x,t))
    (g := fun z : RareInput d m V => (z.1,z.2.1)) (measurable_fst.prodMk measurable_snd.fst)
    (E.reverse x t.1 h.1)
  have hh := runs H x (Sensor.completed (Chain.fst ((M x).result t.1)) t.2) h.2
  have hp := (Program.RunsLE.pre (w := ((x,t),(M x).result t.1)) rareBatch_m hh).map
    (rareReport_m n)
  rw [Sensor.fromLocal_eq,← rareReport_eq H n x t]
  exact hr.bind hp

def rareRun (m : ℕ) (n : ℝ) :
    Run (rare p D m n) f (localLaw d seedLaw m ν)
      (fun x => (Path.sensor H x).fromLocal n (M x)) (rareWork H M) where
  ms := rareOutput_m H E m n
  mw := rareWork_m H E m
  ready := rareReady H E m
  mr := rareReady_m H E m
  full := rareFull H E m
  runs := rareRuns H E n

include E in
theorem rareCost [IsProbabilityMeasure ν] (m : ℕ) (x : Space d) (hr : 1 ≤ r)
    {G : Space d → ℝ} (he : Local.Estimate (M x) η ν G r B) (hB : 0 ≤ B) :
    queryCost (localLaw d seedLaw m ν) (rareWork (m:=m) H M x) r ≤
      ENNReal.ofReal (((m:ℝ)+1)*C + (2*B + Local.reverseFactor r)) := by
  have hm : Measurable (fun t : LocalTape d ℝ m V =>
      work H x (Sensor.completed (Chain.fst ((M x).result t.1)) t.2)) :=
    (work_m H m).comp (rareBatch_m.comp
      ((rareAttach_m E m).comp (measurable_const.prodMk measurable_id)))
  have hw : queryCost (localLaw d seedLaw m ν) (fun t =>
      work H x (Sensor.completed (Chain.fst ((M x).result t.1)) t.2)) r ≤
      ENNReal.ofReal (((m:ℝ)+1)*C) :=
    Chain.conditional_cost hm (by linarith) fun v =>
      work_fill H m x (Chain.fst ((M x).result v)) hr
  have hf : MeasurePreserving Prod.fst (localLaw d seedLaw m ν) ν := measurePreserving_fst
  have hc := H.nonneg
  have ha := Local.reverseFactor_nonneg r
  rw [ENNReal.ofReal_add (by positivity) (by positivity),add_comm]
  exact (Allocation.queryCost_add _ ((M x).measurableReverseWork.comp hf.measurable) hm hr).trans
    (add_le_add ((Allocation.queryCost_comp hf (M x).measurableReverseWork r).trans_le
      he.reverse) hw)

end GaussianTilts.ShortStep
