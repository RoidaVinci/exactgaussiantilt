module

public import GaussianTilts.ShortWork

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.ShortStep

/-! Work for filling an ordinary batch or all slots except a fixed
distinguished increment, and central reverse work after selection. -/

open Step Pilot
open Allocation (queryCost Operations queryCost_comp queryCost_add)
open GaussianTilts.Path (sensor)

def branchFactor (r : ℝ) :=
  max (Real.exp 2*(lossRate+1)*(1+Local.forwardFactor r (4*r))) (2+Local.reverseFactor r)

theorem branchFactor_ge (r : ℝ) : 1 ≤ branchFactor r :=
  (show (1:ℝ) ≤ 2+Local.reverseFactor r by linarith [Local.reverseFactor_nonneg r]).trans
    (le_max_right _ _)

theorem branchFactor_local (r : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    2*B + Local.reverseFactor r ≤ branchFactor r * (1+B) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  nlinarith [Local.reverseFactor_nonneg r]

theorem branchFactor_central (r n : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Real.exp 2*(lossRate+1)*Real.exp (-√n/(256*r))*(B+Local.forwardFactor r (4*r)) ≤
    branchFactor r * Real.exp (-√n/(256*r)) * (1+B) := by
  have hf := Local.forwardFactor_nonneg r (4*r)
  have hp := lossRate_pos
  have h : B+Local.forwardFactor r (4*r) ≤
      (1+Local.forwardFactor r (4*r))*(1+B) := by nlinarith
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ Real.exp 2*(lossRate+1)*Real.exp (-√n/(256*r)))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (by positivity))
  exact le_of_eq (by ring)

variable {d m : ℕ} {r C B n : ℝ} {f : Space d → ℝ}
  {p : Randomized d (Space d × Space d) ℝ}
  {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
  {M : Space d → Operations (Space d) U V}
  {η : Measure U} [IsProbabilityMeasure η] {ν : Measure V} {G : Space d → ℝ}
  (H : Execution p f r C)

theorem pilotWork_cost (η : Measure U) [IsProbabilityMeasure η]
    (m : ℕ) (x w : Space d) (hr : 1 ≤ r) :
    queryCost (tapeLaw d seedLaw m η) (pilotWork H x w) r ≤
      ENNReal.ofReal (((m:ℝ)+1)*C) := by
  have hl : MeasurePreserving (fun t => (t.1,t.2.1)) (tapeLaw d seedLaw m η)
      (seedLaw.prod (restLaw d seedLaw m)) :=
    (MeasurePreserving.id seedLaw).prod measurePreserving_fst
  have hm : Measurable (fun t : ℝ × Rest d ℝ m => work H x (Sensor.completed w t)) :=
    (work_m H m).comp (measurable_const.prodMk (attach_meas.comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  exact (queryCost_comp hl hm r).trans_le (work_fill H m x w hr)

theorem centralWork_cost (m : ℕ) (x : Space d) (hr : 1 ≤ r) (hn : 24 ≤ n)
    (hflag : (∫ z, (sensor H x).flag z ∂law d seedLaw) ≤ lossRate*Real.exp (-n/64))
    (hB : 0 ≤ B) (he : Local.Estimate (M x) η ν G r B) :
    queryCost (centralLaw d seedLaw m η) (centralWork H M x) r ≤
      ENNReal.ofReal (((m:ℝ)+1)*C + branchFactor r * Real.exp (-√n/(256*r)) * (1+B)) := by
  have hc := H.nonneg
  have hf := zero_le_one.trans (branchFactor_ge r)
  have hl : MeasurePreserving (fun t => t.1.1) (centralLaw d seedLaw m η)
      (batchLaw d seedLaw m) := measurePreserving_fst.comp measurePreserving_fst
  have hm : Measurable (work H x (m:=m)) := (work_m H m).comp
    (measurable_const.prodMk measurable_id)
  have hp := (queryCost_comp hl hm r).trans_le (work_all H m x hr)
  have hq := (sensor H x).centralTriggered_cost (m:=m) hr hn hflag
    (add_nonneg hB (Local.forwardFactor_nonneg r (4*r))) (he.forward (4*r) (by linarith))
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (queryCost_add _ (hm.comp hl.measurable)
    ((sensor H x).centralTriggered_meas (M x)) hr).trans
      (add_le_add hp (hq.trans (ENNReal.ofReal_mono (branchFactor_central r n hB))))

end GaussianTilts.ShortStep
