module

public import GaussianTilts.PoolCompile
public import GaussianTilts.ProgramBorel

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GaussianTilts.Paper.Balanced.Wrapper

open Allocation.Restart (stream)

section Borel

variable {F R : Type} [MeasurableSpace F] [MeasurableSpace R]
  [StandardBorelSpace F] [StandardBorelSpace R]

local instance entry_borel (d : ℕ) : StandardBorelSpace (Start.Tape d F R) :=
  Program.standardBorel_sum (X:=Leave.Ordinary d F) (Y:=R)

local instance ticket_borel (p : Plan) : StandardBorelSpace (p.Ticket F) :=
  Program.standardBorel_sigma (D:=fun j => p.Board j F)

/-- One tree for all unit-Lipschitz objectives, with simultaneous mean and
second moment control. No scores or prices computed from unqueried values
enter the adaptive decision rule. -/
theorem sampler (p : Plan) (hp : p.Valid) (b : Budget) :
    ∃ C ≥ (0:ℝ), ∀ (d : ℕ) (F R : Type) [MeasurableSpace F] [MeasurableSpace R]
      [StandardBorelSpace F] [StandardBorelSpace R] (μ : Measure F) (ν : Measure R)
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (D : Routines d F R),
    ∃ A : Algorithm (Query d) (E d), ∀ f, Lip 1 f → ∀ M,
      Implements D f M μ ν → M.Within f μ ν p b → Paid A f (b.mean p) C := by
  refine ⟨Try.restartFee p b,(Try.restartFee_pos hp b).le,?_⟩
  intro d F R _ _ _ _ μ ν _ _ D
  refine ⟨Compile.tree (Try.program hp D).repeatTrials (stream (Try.law d hp μ ν)),?_⟩
  intro f hl M h hw
  have hf := (lip_iff zero_le_one).mp hl
  have he := Try.event_m hp M hf.measurable
  have hy := Try.out_m hp M hf.measurable
  have hc := Try.cost_m hp M hf.measurable
  exact Compile.paid (Program.runsLE_repeat_ae he (Try.success_ne hp h hf)
    (Eventually.of_forall (Try.runs hp h)))
    (Allocation.Restart.report_measurable he hy)
    (Allocation.Restart.count_measurable he hc) hf
    (Try.report_target hp h hf) (Try.mean_bound hp h hf hw) (Try.square_bound hp h hf hw)

end Borel

end GaussianTilts.Paper.Balanced.Wrapper
