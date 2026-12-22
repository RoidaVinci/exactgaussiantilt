module

public import GaussianTilts.RecursionInduction
public import GaussianTilts.Lower

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

namespace GaussianTilts.Recursion

/-! Theorem 5 followed by Theorem 1. Only the two unit-compiler
specializations and the uniform single short-step lemma are parameters. -/

theorem robust (hu : UnitSampler.UnitCompiler) (ht : TerminalCompiler)
    (hshort : Path.Short) : RobustTheorem := by
  intro r hr
  obtain ⟨A,m,H⟩ := bounds hshort hr (UnitSampler.constant_pos hr).le
  obtain ⟨N,c,C,G⟩ := Schedule.schedule H.one hr H.minimum
    UnitSampler.precision_pos (fraction_pos hr A)
  exact ⟨c,budget r A C,G.c_pos,budget_pos hr A C,inductive_bound hu ht hr H G⟩

theorem sharp (hu : UnitSampler.UnitCompiler) (ht : TerminalCompiler)
    (hshort : Path.Short) : SharpOrder :=
  sharpOrder_of_robust (robust hu ht hshort)

end GaussianTilts.Recursion
