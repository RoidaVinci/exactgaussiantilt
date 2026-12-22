module

public import GaussianTilts.PaperStepProofBounds
public import GaussianTilts.PaperRoutineProof

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
noncomputable section
namespace GaussianTilts.Paper.Increment

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 900000

variable {d : ℕ} {n B s h ξ r D : ℝ} {f : E d → ℝ} {U : Sampler d}

abbrev LocalRoutine (d : ℕ) := Local.LocalCode (Space d) (Space d) d ℝ

def plan (U : Sampler d) (B s h n : ℝ) (C : LocalRoutine d) : Plan d where
  U := Local.ForwardTape d ℝ
  standard := Local.forward_standard
  ν := Local.forwardLaw d seedLaw
  split t := ((Path.suffixSeed t,Path.prefixSeed t),Program.uniformSeed (Path.triggerSeed t))
  independent := Path.triple_law
  pair := Routine.ofProgram (Path.pairProgram U B s h n)
  extra := Routine.ofProgram C.forward

abbrev Outcome (C : LocalRoutine d) (f : E d → ℝ) (B s h n r D : ℝ) :=
  Local.Outcome C f (gaussian d) seedLaw (Path.l f B s h) (1/√n) r (D * scale (B-s-h))

variable {C : LocalRoutine d}

def record (U : Sampler d) (hf : Measurable f) (T : Outcome C f B s h n r D) :
    Record (plan U B s h n C) where
  plus z := (Path.stepPilot U B s n).out (Path.l f B s h z.1.1 z.1.2) z.2
  minus z := (Path.stepPilot U B s n).out (Path.tail f B s z.1) z.2
  star z := (T.M z.1).S z.2.1 z.2.2
  mp := Pilot.Parameters.out _ (Path.translated_m hf (Path.suffixPoint_m d B s h)) measurable_snd
  mm := Pilot.Parameters.out _ (Path.translated_m hf (Path.shift_m B s measurable_fst measurable_snd)) measurable_snd
  ms := T.execution.measurableS

theorem pilots (H : Path.Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hD : 0 ≤ D) (hU : ExactOn U 1 ξ r D)
    (T : Outcome C f B s h n r D) (x : E d) :
    (record U hf.1 T).Pilots x f B s h n := by
  have hq := H.stage_pilot hn hξ hr hD hU
  exact ⟨Path.pilot_tail hq (H.prefix_observed hf (x,0)) (MeasurePreserving.id seedLaw),
    fun w => ⟨Path.pilot_tail hq (H.suffix_observed hf (x,w)) (MeasurePreserving.id seedLaw),
      Path.sensor_accurate H hn hf hξ hr hD hU x w⟩⟩

def workConstant (r D : ℝ) := max (Path.pairConstant D) (max D (Local.forwardFactor r r))

theorem workConstant_pos (r : ℝ) (hD : 0 ≤ D) : 0 < workConstant r D :=
  (Path.pairConstant_pos hD).trans_le (le_max_left _ _)

theorem implemented (H : Path.Segment B s h n) (hn : 24 ≤ n) (hf : IsObserved B ξ f)
    (hξ : ξ ≤ 1) (hr : 1 ≤ r) (hD : 0 ≤ D) (hU : ExactOn U 1 ξ r D)
    (T : Outcome C f B s h n r D) :
    (record U hf.1 T).Implemented f B s h n r (workConstant r D) := by
  let Q := Path.pairExecution H hn hf hξ hr hD hU
  have hr' : 0 < r := zero_lt_one.trans_le hr
  refine ⟨Q.cost,fun z => (T.M z.1).forwardWork z.2.1 z.2.2,Q.cost_m,
    T.execution.measurableForwardWork,fun x => ⟨fun w => ⟨?_,?_,?_⟩,?_⟩⟩
  · exact (Q.ae_runs (x,w)).mono fun _ hq => Routine.ofProgram_runs hq
  · refine (Allocation.queryCost_moment _ _ hr').symm.trans_le ((Q.bound (x,w)).trans (ENNReal.ofReal_mono ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (scale_pos _).le
  · exact (T.execution.forwardFull x w).mono fun t ht =>
      Routine.ofProgram_runsLE (T.execution.forward x w t ht)
  · unfold work
    change eLpNorm (fun w => (Allocation.queryMoment _ _ r) ^ (1/r)) _ _ ≤ _
    simp_rw [← Allocation.queryCost_moment _ _ hr']
    refine ((T.estimate x).forward r hr).trans (ENNReal.ofReal_mono ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (scale_pos _).le) ((le_max_right _ _).trans (le_max_right _ _))

end GaussianTilts.Paper.Increment
