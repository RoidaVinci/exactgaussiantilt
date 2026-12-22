module

public import GaussianTilts.ShortTheorem
public import GaussianTilts.GridDyadic
public import GaussianTilts.PilotMinimax

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace GaussianTilts

/-- Theorem 5. All local and path constructions are discharged. -/
theorem theorem2 : RobustTheorem :=
  Recursion.robust compiled_unit compiled_terminal ShortStep.short

/-- Theorem 1. Sharp minimax order including the exact case and every
fixed real moment order at least one. -/
theorem theorem1 : SharpOrder := sharpOrder_of_robust theorem2

/-- Corollary 15. The policy depends only on the public parameters and
rounding function. It is selected before either the potential or table. -/
theorem corollary10 {r : ℝ} (hr : 1 ≤ r) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ {d : ℕ} {a η L B : ℝ}
      {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y},
      0 < a → 0 ≤ η → 0 ≤ L → L^2 ≤ B →
      gridBudget d L a η ≤ tolerance d B c → Measurable ρ →
      Grid.Rounded d a η L (Real.exp (2 * gridBudget d L a η) - 1) r (D * scale B) ρ :=
  Grid.corollary10 theorem2 hr

/-- Sufficient number of fractional bits, including L = 0. -/
theorem fractional_bits {r : ℝ} (hr : 1 ≤ r) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {d : ℕ} {L ε : ℝ}, 0 < d → 0 ≤ L → 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n:ℝ) ≤ K * Grid.size d L ε ∧
        ∀ {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y}, Measurable ρ →
          Grid.Rounded d (Grid.mesh n) (Grid.mesh n) L ε r (D * scale (Grid.publicBudget L)) ρ :=
  Grid.fractional_bits theorem2 hr

/-- Sharp large-L query upper rate for dyadic input and bounded reply
error, uniformly in the requested precision. -/
theorem dyadic_rate {r : ℝ} (hr : 1 ≤ r) :
    ∃ K D : ℝ, 0 < K ∧ 0 < D ∧ ∀ {d : ℕ} {L ε : ℝ}, 0 < d → 1 ≤ L → 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n:ℝ) ≤ K * Grid.size d L ε ∧
        ∀ {Y : Type*} [MeasurableSpace Y] {ρ : Space d → Y}, Measurable ρ →
          Grid.Rounded d (Grid.mesh n) (Grid.mesh n) L ε r (D * rate L) ρ :=
  Grid.dyadic_rate theorem2 hr

end GaussianTilts
