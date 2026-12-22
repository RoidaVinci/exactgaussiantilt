module

public import GaussianTilts.LocalBuild
public import GaussianTilts.RecursionTheorem

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- All three specializations use the same implementation of the local
constructor. No sampler existence is imported as an assumption. -/
theorem compiled_unit : UnitSampler.UnitCompiler := fun hd => Local.build hd

theorem compiled_terminal : Recursion.TerminalCompiler := fun hd => Local.build hd

theorem compiled_latent {d : ℕ} (hd : 0 < d) :
    Local.Compiler (Space d) (Space d) d (Space d) ℝ := Local.build hd

/-- Corollary 11. A fixed measurable policy, uniformly over every perturbation
in the prescribed class. The dimension-zero case is included. -/
theorem corollary6 (r : ℝ) (hr : 1 ≤ r) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧
      ∀ (d : ℕ) (B ξ : ℝ), 0 ≤ B → B ≤ 1 → 0 ≤ ξ → ξ ≤ tolerance d B c →
        ∃ P : Sampler d, ExactOn P B ξ r D :=
  ⟨_,_,UnitSampler.precision_pos,UnitSampler.constant_pos hr,
    fun _ _ _ hB hb hξ ht => UnitSampler.base_tolerance compiled_unit hr hB hb hξ le_rfl ht⟩

/-- Proposition 13, now without a unit-sampler hypothesis. -/
theorem proposition8 (r : ℝ) (hr : 1 ≤ r) :
    ∃ c C, 0 < c ∧ 0 < C ∧ Pilot.PilotBound r c C :=
  UnitSampler.pilot_of_compiler compiled_unit hr

end GaussianTilts
