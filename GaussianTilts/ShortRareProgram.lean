module

public import GaussianTilts.ShortRun

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.ShortStep

/-! Local reverse branch. First execute the local reverse primitive.
Then fill every pilot slot with a fresh seed and test the distinguished
one. We also fill slots after a failed local draw, with a default point.
A failed local draw can never be turned into success by the pilots. -/

open Step
open Allocation (Operations Result queryCost)
variable {d m : ℕ} {n r B C : ℝ} {f : Space d → ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {η : Measure U} {ν : Measure V}
  {p : Pilot.Randomized d (Space d × Space d) ℝ}
  {D : Local.Code (Space d) (Space d) d U V}
  {M : Space d → Operations (Space d) U V}

abbrev RareInput (d m : ℕ) (V : Type) := Space d × LocalTape d ℝ m V

def rareBatch (z : RareInput d m V × Result (Space d)) :=
  (z.1.1, Sensor.completed (Chain.fst z.2) z.1.2.2)

theorem rareBatch_m :
    Measurable (rareBatch (d:=d) (m:=m) (V:=V)) :=
  measurable_fst.fst.prodMk (Sensor.completed_meas.comp
    ((Chain.fst_meas.comp measurable_snd).prodMk measurable_fst.snd.snd))

def rareReport (n : ℝ) (z : (RareInput d m V × Result (Space d)) × Values m) :
    Result (Space d) := by
  classical
  exact if z.1.2 ∈ Chain.success ∧ Path.threshold z.1.1.2.2.1 ≤ z.2 none then
    .inr (Chain.fst z.1.2, central z.2 + kappa n * Chain.snd z.1.2) else .inl ()

theorem rareReport_m (n : ℝ) :
    Measurable (rareReport (d:=d) (m:=m) (V:=V) n) := by
  have h₁ : MeasurableSet {z : (RareInput d m V × Result (Space d)) × Values m |
      z.1.2 ∈ Chain.success} :=
    Chain.success_meas.preimage measurable_fst.snd
  have h₂ : MeasurableSet {z : (RareInput d m V × Result (Space d)) × Values m |
      Path.threshold z.1.1.2.2.1 ≤ z.2 none} :=
    measurableSet_le (Path.threshold_m.comp measurable_fst.fst.snd.snd.fst)
      ((measurable_pi_apply none).comp measurable_snd)
  exact Measurable.ite (h₁.inter h₂) (measurable_inr.comp
    ((Chain.fst_meas.comp measurable_fst.snd).prodMk
      ((central_meas.comp measurable_snd).add
        (measurable_const.mul (Chain.snd_meas.comp measurable_fst.snd))))) measurable_const

def rare (p : Pilot.Randomized d (Space d × Space d) ℝ)
    (D : Local.Code (Space d) (Space d) d U V) (m : ℕ) (n : ℝ) :
    Program (Space d) (RareInput d m V) (Result (Space d)) :=
  (D.reverse.pre (fun z : RareInput d m V => (z.1,z.2.1))
    (measurable_fst.prodMk measurable_snd.fst)).bind
    (((pilots p m).pre rareBatch rareBatch_m).map (rareReport n) (rareReport_m n))

variable (H : Pilot.Execution p f r C)

omit [MeasurableSpace V] in
theorem rareReport_eq (n : ℝ) (x : Space d) (t : LocalTape d ℝ m V)
    (v : Result (Space d)) :
    rareReport n (((x,t),v),values (Path.sensor H x) (Sensor.completed (Chain.fst v) t.2)) =
      (Path.sensor H x).finish n v t.2 := by
  classical
  cases v with
  | inl _ => simp [rareReport, Sensor.finish]
  | inr q =>
    rcases q with ⟨w,s⟩
    simp only [rareReport,Chain.success_right,true_and,Chain.fst_right,Chain.snd_right,
      central_eq,Sensor.finish,Sum.elim_inr,Sensor.tested]
    simp only [Sensor.request,mem_ofPred_eq,values,Sensor.completed,attach_first]
    rfl

def rareWork (M : Space d → Operations (Space d) U V)
    (x : Space d) (t : LocalTape d ℝ m V) :=
  (M x).reverseWork t.1 + work H x (Sensor.completed (Chain.fst ((M x).result t.1)) t.2)

def rareAttach (M : Space d → Operations (Space d) U V) (z : RareInput d m V) :=
  (z,(M z.1).result z.2.1)

variable (E : Local.Execution D f M η ν)

include E in
theorem rareAttach_m (m : ℕ) :
    Measurable (rareAttach (m:=m) M) :=
  measurable_id.prodMk (E.measurableResult.comp (measurable_fst.prodMk measurable_snd.fst))

include E in
theorem rareWork_m (m : ℕ) :
    Measurable (Function.uncurry (rareWork (m:=m) H M)) :=
  (E.measurableReverseWork.comp (measurable_fst.prodMk measurable_snd.fst)).add
    ((work_m H m).comp (rareBatch_m.comp (rareAttach_m E m)))

theorem rareValues_m (m : ℕ) :
    Measurable (fun z : Space d × Batch d ℝ m => values (Path.sensor H z.1) z.2) :=
  Measurable.of_eval fun i => H.out_m.comp (slotInput_m d i)

include E in
theorem rareOutput_m (m : ℕ) (n : ℝ) :
    Measurable (fun z : RareInput d m V => (Path.sensor H z.1).fromLocal n (M z.1) z.2) := by
  have hm := rareAttach_m E m
  have hme := (rareReport_m n).comp
    (hm.prodMk ((rareValues_m H m).comp (rareBatch_m.comp hm)))
  convert hme using 1
  funext z
  rw [Sensor.fromLocal_eq]
  exact (rareReport_eq H n z.1 z.2 ((M z.1).result z.2.1)).symm

end GaussianTilts.ShortStep
