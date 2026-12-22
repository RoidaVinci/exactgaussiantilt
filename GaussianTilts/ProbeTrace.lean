module

public import GaussianTilts.ProbeTraceExtra
public import GaussianTilts.ProbeTraceRetry

@[expose] public section

/-! The scalar decision tree is driven by a single stream of independent
trials. Its paid queries agree in order with the Gaussian construction. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal GaussianTilts.Program
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper.Trace

open Arc Allocation.Restart

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {p : Plan} {d : ℕ}

theorem law_eq (hp : p.Valid) (d : ℕ) [IsProbabilityMeasure (forwardLaw d)] :
    law (rules hp) d = First.attempt hp d := by
  have ha (i : ℕ) (b : Bool) : amplitude i b = Wrapper.amplitude i b := by
    cases i <;> cases b <;> rfl
  simp only [law,entries,reverse,padding,leaf,ha]
  rfl

theorem follows (hp : p.Valid) (hd : 0 < d) [IsProbabilityMeasure (forwardLaw d)]
    [IsProbabilityMeasure (reverseLaw d)] (rearrange : Ehrhard) (comparison : Pinelis) :
    Follows (rules hp) (First.samplerTree hp d) := by
  unfold Follows
  rw [law_eq hp d]
  let μ := stream (First.attempt hp d)
  have hP : IsProbabilityMeasure (First.attempt hp d) := inferInstance
  let D := Program.decode μ
  have hD := Program.decode_law μ
  refine ⟨hP,D,hD,?_⟩
  intro f hl
  have hf := (lip_iff zero_le_one).mp hl
  have h := implemented hd rearrange comparison hl
  have he := Try.event_m hp (values hf.measurable) hf.measurable
  have hs := hD.quasiMeasurePreserving.ae
    (stops_ae (First.attempt hp d) he (Try.success_ne hp h hf))
  filter_upwards [hs] with t ht
  have hr := Run.repeatTrials (logs := fun i => trial (rules hp) f (Program.decode μ t i))
    ht (fun i => trial_run f hp h (Program.decode μ t i))
  have ht' := Run.pre f (Program.decode_measurable μ) (w := t) hr
  exact ⟨_,_,_,ht'.follows⟩

/-- Theorem 2 with the Gaussian inputs, projection, sign bias, screening,
and a full transcript including every rejected attempt. -/
theorem gaussian_trace (rearrange : Ehrhard) (comparison : Pinelis)
    (contract : Caffarelli) (ls : Gross) : Claim := by
  let hp := Economy.valid
  refine ⟨scales.2,Try.restartFee Economy.plan fixedBudget,rules hp,(Try.restartFee_pos hp _).le,
    rules_valid hp,?_⟩
  intro d hd
  let := forward_probability hd
  let := reverse_probability hd
  refine ⟨First.samplerTree hp d,First.gaussian hp hd,follows hp hd rearrange comparison,?_⟩
  intro f hl
  have hf := (lip_iff zero_le_one).mp hl
  have h := implemented hd rearrange comparison hl
  have hw := within rearrange contract ls hd hl (p := Economy.plan) rfl
  have he := Try.event_m hp (values hf.measurable) hf.measurable
  have hy := Try.out_m hp (values hf.measurable) hf.measurable
  have hc := Try.cost_m hp (values hf.measurable) hf.measurable
  exact Compile.paid (Program.runsLE_repeat_ae he (Try.success_ne hp h hf)
    (Filter.Eventually.of_forall (Try.runs hp h)))
    (report_measurable he hy) (count_measurable he hc) hf
    (Try.report_target hp h hf)
    ((Try.mean_bound hp h hf hw).trans (ENNReal.ofReal_mono Economy.cost_upper))
    (Try.square_bound hp h hf hw)

end GaussianTilts.Paper.Balanced.Wrapper.Trace
